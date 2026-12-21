import HeritageFormalSecurity.ApprovedArchitecture

/-!
# Credential placement: which sets of credentials a single location may hold

Abstract model. It refines `ApprovedArchitecture` from
capabilities to credentials. A location is anything one party can take over
as a whole: a host, a secrets file, a workstation, a
provider account. What it holds is the join of the grants of its credentials.

Worst case for every location: the owner's retained time-lock round has
passed (public drand) and the password is in the adversary's dictionary.

`publish`: the location can change the code that runs on owners' devices
(the bytes of the PWA, a signed store release, or a repository route that
ends in either). A changed client receives the password and the device's own
step-up the next time the owner unlocks, and asks the Key Authority with the
device's own signature. So `publish` reaches the root of every owner who runs
the changed client, without any server credential. The model counts it as a
root route; the model does not bound how many owners it reaches.
-/

namespace HeritageFormalSecurity.CredentialPlacement

open HeritageFormalSecurity.ApprovedArchitecture

/-- What a credential, or a location, gives. -/
structure Grant where
  hRows : Bool
  hHost : Bool
  kDump : Bool
  kSql : Bool
  kSecrets : Bool
  kRuntime : Bool
  publish : Bool
  deriving DecidableEq, Repr

def Grant.none : Grant := ⟨false, false, false, false, false, false, false⟩

def join (a b : Grant) : Grant :=
  ⟨a.hRows || b.hRows, a.hHost || b.hHost, a.kDump || b.kDump, a.kSql || b.kSql,
    a.kSecrets || b.kSecrets, a.kRuntime || b.kRuntime, a.publish || b.publish⟩

/-- A location holding these credentials. -/
def holding (l : List Grant) : Grant := l.foldr join Grant.none

/-- The capability set of the location, in the worst case (mature share,
guessed password), with no legacy rows and no Z-edge key copy on H. -/
def toCap (g : Grant) : Cap :=
  ⟨g.hRows, g.hHost, false, g.kDump, g.kSql, g.kSecrets, g.kRuntime, false, false,
    true, true, false⟩

/-- Root through the servers (the approved architecture). -/
def serverRoute (g : Grant) : Bool := compromise false (toCap g)

/-- Root by any route: the servers, or a changed client. -/
def reaches (g : Grant) : Bool := serverRoute g || g.publish

/-! ## The placement rule -/

/-- A location alone reaches an owner's root if and only if it can change
client code, or it holds H rows together with the KA runtime, or together
with SQL at K and K's edge function secrets. Nothing else a single location holds
reaches a root. -/
theorem reaches_iff (g : Grant) :
    reaches g = true ↔
      g.publish = true ∨
        (g.hRows = true ∧ (g.kRuntime = true ∨ (g.kSql = true ∧ g.kSecrets = true))) := by
  rcases g with ⟨a, b, c, d, e, f, p⟩
  cases a <;> cases d <;> cases e <;> cases f <;> cases p <;>
    simp [reaches, serverRoute, toCap, compromise, root, legacy, eff, factor, password]

/-- The H host alone is not a server route. -/
theorem h_side_alone_no_server_route (c d : Bool) :
    serverRoute ⟨true, true, false, false, false, false, c && d⟩ = false := by
  cases c <;> cases d <;> decide

/-! ## Credentials (classes, by what they give) -/

/-- Root on the H host, or the console of the provider of H. The PWA served
by H runs on the H host, so this also changes client code. -/
def hRoot : Grant := ⟨true, true, false, false, false, false, true⟩

/-- The Heritage runtime environment on H: database URL, storage keys. -/
def hRuntimeEnv : Grant := ⟨true, false, false, false, false, false, false⟩

/-- An account token at the provider of K for the account that administers K: SQL
through the provider's management API, function deployment, backups. -/
def kAccountToken : Grant := ⟨false, false, true, true, true, true, false⟩

/-- The KA database URLs (edge role, admin role). SQL only. -/
def kDatabaseUrl : Grant := ⟨false, false, true, true, false, false, false⟩

/-- The App project's service role key: App sessions and email links. No
capability at K (the KA requires an active device signature). -/
def appServiceRole : Grant := Grant.none

/-- A credential that ships client code: store signing and upload keys, a
DNS token for the app's domain, or repository rights that end in a
publishing run without another person's approval. -/
def clientPublisher : Grant := ⟨false, false, false, false, false, false, true⟩

/-- A repository credential that can open pull requests but cannot publish:
publishing needs the approval of another person. -/
def prOnly : Grant := Grant.none

/-! ## Results for the audit -/

/-- The H server with the account token of the provider of K in a file reaches the root
through the servers. This is OP2 failing. -/
theorem server_with_account_token :
    serverRoute (holding [hRuntimeEnv, kAccountToken]) = true := by decide

/-- The H server with only its runtime, the App service role and a
pull-request-only repository credential has no server route. -/
theorem server_runtime_only :
    serverRoute (holding [hRuntimeEnv, appServiceRole, prOnly]) = false := by decide

/-- All of K's credentials together, without H rows, reach nothing. -/
theorem k_side_only :
    reaches (holding [kAccountToken, kDatabaseUrl, appServiceRole]) = false := by decide

/-- Root on H has no server route, but it serves the PWA: it reaches every
owner who unlocks the changed PWA. Claim 1 holds through the servers; for PWA
owners the H host is also a client publisher. -/
theorem h_root_reaches_pwa_owners :
    serverRoute hRoot = false ∧ reaches hRoot = true := by decide

/-- A repository credential that publishes without another approval makes
any location that holds it a root route, the H server included. -/
theorem publisher_on_server :
    reaches (holding [hRuntimeEnv, clientPublisher]) = true := by decide

/-- A temporary account token used for one intervention: while it lives,
the location that holds it with H rows reaches the root; once it is revoked
or expired, the location is back to its runtime set. -/
theorem temporary_token (live : Bool) :
    serverRoute (holding (hRuntimeEnv :: if live then [kAccountToken] else [])) = live := by
  cases live <;> decide

/-! ## Instances (names only) -/

/-- Everything the operator's workstation reaches during the implementation
phase. -/
def workstationAll : Grant := ⟨true, true, true, true, true, true, true⟩

/-- An SSH key on H that a workstation accepts makes the H server the
workstation: the server route opens. Such a key pair was found on H;
whether the workstation accepts it was not checked. -/
theorem h_with_key_to_workstation :
    serverRoute (holding [hRuntimeEnv, workstationAll]) = true := by decide

/-- A CI runner on H that runs as root, or as a member of the docker group,
gives root on H to whoever can make a workflow run on it: a repository
credential with push and workflow rights, or the repository host itself.
Such a credential is then `hRoot`: no server route by itself, but the PWA. -/
def repoWriteWithHostRunner : Grant := hRoot
theorem repo_write_with_host_runner :
    serverRoute repoWriteWithHostRunner = false ∧ reaches repoWriteWithHostRunner = true := by
  decide

/-- The same credential while the account token of the provider of K sits on H: the
runner reads it as root, and the server route opens. -/
theorem repo_write_with_host_runner_today :
    serverRoute (holding [repoWriteWithHostRunner, kAccountToken]) = true := by decide

/-- A mailbox that recovers the account at the provider of H, when its second
factor is absent, is `hRoot`; with the second factor enforced it gives
nothing at the provider of H. -/
def mailbox (hPlatformSecondFactor : Bool) : Grant :=
  if hPlatformSecondFactor then Grant.none else hRoot
theorem mailbox_needs_second_factor :
    reaches (mailbox false) = true ∧ reaches (mailbox true) = false := by decide

/-- Copies of the same credentials in one location change nothing: three
secrets files under `/root` are one location. -/
theorem duplicate_copies_neutral (g : Grant) : join g g = g := by
  rcases g with ⟨a, b, c, d, e, f, p⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases p <;> rfl

/-- The operator's workstation in Heritage 1.0 (assumption OP3): it reaches H (root,
hence the PWA) and holds no Key Authority credential outside an
intervention; during an intervention it holds them. -/
def workstationBaseline (intervention : Bool) : Grant :=
  if intervention then workstationAll else hRoot

/-- With the SSH link between H and the workstation kept, H together with
the workstation has a server route exactly during an intervention. -/
theorem link_server_route_only_in_intervention (i : Bool) :
    serverRoute (holding [hRoot, workstationBaseline i]) = i := by
  cases i <;> decide

end HeritageFormalSecurity.CredentialPlacement
