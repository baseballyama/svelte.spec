<script>
	import Child from './Child.svelte';
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p, q = true, r, ...rest } = $props();
	const c = await (rest.x ?? 'n');
</script>

<p>{c}-{r}</p><Child v={rest.x} /><Child v={rest.x} /><i>{runs}</i>
