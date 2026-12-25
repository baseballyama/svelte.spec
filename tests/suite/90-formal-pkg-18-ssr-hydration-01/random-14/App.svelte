<script>
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p, ...rest } = $props();
	const c = rest.q === '<&';
</script>

<p>{rest.q}-{c}</p>{#if rest.x}<b>{c}-{p}</b>{:else}<b>{c}-{rest.q}</b>{#each [] as i1}<p>{rest.x}-{rest.q}</p>{/each}{/if}{#each ['x', 'y'] as i0}<p>{c}-{i0}</p>{/each}{@html '<em>' + (rest.x ? 1 : 2) + '</em>'}<svelte:head><meta name={p}></svelte:head>
