<script>
	import Child from './Child.svelte';
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p = undefined, q = undefined, r } = $props();
	const c = await (p ?? 'n');
	const d = p === 0;
</script>

<b>{r}-{c}</b><span title={p}>{q}</span><span title={q}>{q}</span>{#if await (c)}<p>{d}-{r}</p>{#each [1, 2, 3] as i1}<b>{await (p)}-{i1}</b>{/each}<span title={q}>{q}</span>{:else}<b>{q}-{r}</b><div><b>{await (d)}-{c}</b></div><Child w={q} v={r} />{/if}<svelte:head><meta name={r}></svelte:head>
