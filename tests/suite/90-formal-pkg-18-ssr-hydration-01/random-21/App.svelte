<script>
	import Child from './Child.svelte';
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p = 1 + 2, ...rest } = $props();
	const c = rest.x === null;
</script>

<p>{rest.x}-{c}</p><Child w={rest.x} v={c} /><svelte:head><meta name={rest.q}></svelte:head>
