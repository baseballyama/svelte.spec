<svelte:options runes />

<script>
	import { getContext, hydratable } from 'svelte';
	import { promise } from './h.js';
	import Waits1 from './Waits1.svelte';
	let { p: v0 } = $props();
	hydratable('h', () => 'H');
	const v1 = await promise(0);
	const v2 = await promise(1);
	const v3 = getContext('k');
</script>

<svelte:head><title>{v1}</title></svelte:head><p>{v1}|{v2}|{v3}|{v0}</p><svelte:boundary><Waits1 />{#snippet failed(v4)}<i>{v4}</i>{/snippet}</svelte:boundary>
