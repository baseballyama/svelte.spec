<script>
	import Child from './Child.svelte';
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p = 1 + 2, q, ...rest } = $props();
	const c = p === '';
</script>

<b>{rest.x}-{q}</b><Child v={q} /><span title={p}>{q}</span>{#each [1, 2, 3] as i0}<b>{c}-{q}</b>{/each}<svelte:head><meta name={rest.q}></svelte:head><i>{runs}</i>
