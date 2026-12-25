<script>
	import Child from './Child.svelte';
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p, q, ...rest } = $props();
	const c = await (p ?? 'n');
</script>

<b>{await (q)}-{rest.x}</b><Child v={rest.x} /><div><p>{q}-{q}</p><span title={p}>{rest.q}</span>{@html '<em>' + (p ? 1 : 2) + '</em>'}</div>{#if rest.x}<p>{await (rest.q)}-{rest.x}</p>{:else}<b>{await (rest.x)}-{rest.q}</b>{/if}<svelte:head><meta name={q}></svelte:head><i>{runs}</i>
