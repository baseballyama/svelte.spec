<script>
	import C from './C.svelte';
	let o = { s: 1 }, call = 's', y = 1, z = 2;
</script>

{@html o}
{#if o}<p>{@html o}</p>{/if}
