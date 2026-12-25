<script>
	import Child from './Child.svelte';
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p = 1 + 2, ...rest } = $props();
	const c = await (rest.q ?? 'n');
</script>

<p>{rest.x}-{rest.x}</p><Child w={c} v={rest.x} />{#if rest.q}<p>{rest.x}-{rest.q}</p><Child v={c} />{/if}<svelte:head><meta name={rest.x}></svelte:head><i>{runs}</i>
