<script>
	import C from './C.svelte';
	let o = { s: 1 }, call = 's', y = 1, z = 2;
</script>

{#if o}<svelte:self>{@const a = 1}{a}</svelte:self>{/if}
