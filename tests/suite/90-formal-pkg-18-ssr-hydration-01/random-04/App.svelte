<script>
	import { hydratable } from 'svelte';
	import Child from './Child.svelte';
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p, q, r } = $props();
	const c = hydratable("é\"", () => [r, 3]);
</script>

<b>{c.length}-{c.length}</b><div><p>{q}-{q}</p></div>{#if c.length}<b>{p}-{q}</b><Child v={p} />{/if}<Child w={c.length} v={p} /><svelte:head><meta name={p}></svelte:head>
