<script>
	import { hydratable } from 'svelte';
	import Child from './Child.svelte';
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p, q = 1 + 2, r } = $props();
	const c = hydratable("<\/script>", () => [p, '<&']);
</script>

<b>{q}-{c.length}</b>{#each [1, 2, 3] as i0}<b>{p}-{c.length}</b>{#each [] as i1}<b>{i1}-{q}</b><Child v={c.length} /><Child v={r} />{/each}{/each}<span title={q}>{q}</span><span title={q}>{r}</span><svelte:head><meta name={p}></svelte:head>
