<script>
	import Child from './Child.svelte';
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p = null } = $props();
	const c = p === undefined;
</script>

<p>{c}-{c}</p><div><p>{c}-{p}</p>{#each [1, 2, 3] as i1}<p>{c}-{p}</p><Child v={i1} /><span title={p}>{p}</span>{/each}</div><svelte:head><meta name={p}></svelte:head><i>{runs}</i>
