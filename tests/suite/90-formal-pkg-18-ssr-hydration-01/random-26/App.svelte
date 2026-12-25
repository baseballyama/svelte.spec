<script>
	import { hydratable } from 'svelte';
	import Child from './Child.svelte';
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p = 1 + 2, q = 1 + 2, r, ...rest } = $props();
	const c = hydratable("<\/script>", () => [rest.x, 's']);
</script>

<b>{c.length}-{rest.x}</b><Child v={p} /><Child w={q} v={q} /><svelte:head><meta name={q}></svelte:head>
