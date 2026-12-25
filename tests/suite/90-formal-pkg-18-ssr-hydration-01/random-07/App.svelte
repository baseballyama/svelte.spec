<script>
	import Child from './Child.svelte';
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p = true, q, r, ...rest } = $props();
	const c = await (rest.q ?? 'n');
	const d = q === 's';
</script>

<b>{await (rest.x)}-{rest.q}</b><Child v={c} /><svelte:head><meta name={rest.x}></svelte:head><i>{runs}</i>
