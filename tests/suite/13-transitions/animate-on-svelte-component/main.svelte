<script>
	import C from './C.svelte';
	function f() {}
	let items = $state([1]);
</script>

{#each items as item (item)}
	<svelte:component this={C} animate:f />
{/each}
