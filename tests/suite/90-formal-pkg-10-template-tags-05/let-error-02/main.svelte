<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

<svelte:component this={C} let:x={z}>{#snippet children()}k{/snippet}</svelte:component>
