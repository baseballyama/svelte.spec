<script>
	const p = {};
	function f() {
		return {};
	}
	const t = { f, 'my-fn': { g: f } };
	const tag = 'li';
	const xs = [1];
</script>

{#each xs as x (x)}<li animate:f>{x}</li>{/each}
{#each xs as x (x)}<svelte:element this={tag} animate:f>{x}</svelte:element>{/each}
{#each xs as x (x)}<li animate:f={p}>{x}</li>{/each}
{#each xs as x (x)}<svelte:element this={tag} animate:f={p}>{x}</svelte:element>{/each}
{#each xs as x (x)}<li animate:f={{ x: 1 }}>{x}</li>{/each}
{#each xs as x (x)}<svelte:element this={tag} animate:f={{ x: 1 }}>{x}</svelte:element>{/each}
{#each xs as x (x)}<li animate:f="{p}">{x}</li>{/each}
{#each xs as x (x)}<svelte:element this={tag} animate:f="{p}">{x}</svelte:element>{/each}
{#each xs as x (x)}<li animate:f='{p}'>{x}</li>{/each}
{#each xs as x (x)}<svelte:element this={tag} animate:f='{p}'>{x}</svelte:element>{/each}
{#each xs as x (x)}<li animate:f = {p}>{x}</li>{/each}
{#each xs as x (x)}<svelte:element this={tag} animate:f = {p}>{x}</svelte:element>{/each}
{#each xs as x (x)}<li animate:f
	=
	"{p}">{x}</li>{/each}
{#each xs as x (x)}<svelte:element this={tag} animate:f
	=
	"{p}">{x}</svelte:element>{/each}
{#each xs as x (x)}<li animate:f={/* c */ p}>{x}</li>{/each}
{#each xs as x (x)}<svelte:element this={tag} animate:f={/* c */ p}>{x}</svelte:element>{/each}
{#each xs as x (x)}<li animate:f="{f({ y: `}` })}">{x}</li>{/each}
{#each xs as x (x)}<svelte:element this={tag} animate:f="{f({ y: `}` })}">{x}</svelte:element>{/each}
{#each xs as x (x)}<li animate:t.f={p}>{x}</li>{/each}
{#each xs as x (x)}<svelte:element this={tag} animate:t.f={p}>{x}</svelte:element>{/each}
{#each xs as x (x)}<li animate:t?.f={p}>{x}</li>{/each}
{#each xs as x (x)}<svelte:element this={tag} animate:t?.f={p}>{x}</svelte:element>{/each}
{#each xs as x (x)}<li animate:t.my-fn.g={p}>{x}</li>{/each}
{#each xs as x (x)}<svelte:element this={tag} animate:t.my-fn.g={p}>{x}</svelte:element>{/each}
{#each xs as x (x)}<li animate:f|local={p}>{x}</li>{/each}
{#each xs as x (x)}<svelte:element this={tag} animate:f|local={p}>{x}</svelte:element>{/each}
{#each xs as x (x)}<li animate:f|global={p}>{x}</li>{/each}
{#each xs as x (x)}<svelte:element this={tag} animate:f|global={p}>{x}</svelte:element>{/each}
{#each xs as x (x)}<li animate:f|local|global={p}>{x}</li>{/each}
{#each xs as x (x)}<svelte:element this={tag} animate:f|local|global={p}>{x}</svelte:element>{/each}
{#each xs as x (x)}<li animate:f|foo={p}>{x}</li>{/each}
{#each xs as x (x)}<svelte:element this={tag} animate:f|foo={p}>{x}</svelte:element>{/each}
{#each xs as x (x)}<li animate:f|global|foo|global={p}>{x}</li>{/each}
{#each xs as x (x)}<svelte:element this={tag} animate:f|global|foo|global={p}>{x}</svelte:element>{/each}
