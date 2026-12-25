<script>
	import { hydratable } from 'svelte';
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p = true, q = null, r = 1 + 2 } = $props();
	const c = hydratable("<\/script>", () => [q, '<&']);
</script>

<p>{c.length}-{p}</p><div><b>{c.length}-{r}</b><span title={p}>{c.length}</span>{#if c.length}<p>{p}-{q}</p><div><b>{q}-{c.length}</b></div>{/if}</div><span title={r}>{r}</span>{@html '<em>' + (r ? 1 : 2) + '</em>'}<svelte:head><meta name={p}></svelte:head>
