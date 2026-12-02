<script>
	function f() {}
	let items = $state([1]);
</script>

{#each items as item (item)}
	<svelte:element this="li" animate:f animate:f>{item}</svelte:element>
{/each}
