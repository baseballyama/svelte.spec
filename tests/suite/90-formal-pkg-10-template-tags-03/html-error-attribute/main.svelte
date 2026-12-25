<script>
	import C from './C.svelte';
	let o = { s: 1 }, call = 's', y = 1, z = 2;
</script>

<svelte:options customRenderer="./renderer.js" />
{#if o}{@html o}{/if}
