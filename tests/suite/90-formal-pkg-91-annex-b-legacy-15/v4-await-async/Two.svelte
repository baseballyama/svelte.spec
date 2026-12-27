<svelte:options runes />

<script>
	import { promise } from './h.js';
	let { p: v0 } = $props();
	const v1 = await promise(0);
	const v2 = await promise(1);
</script>

<svelte:head><title>{v1}</title></svelte:head><p>{v1}|{v2}|{v0}</p>
