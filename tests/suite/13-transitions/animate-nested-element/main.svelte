<script>
	function f() {
		return {};
	}
	let items = $state([1, 2]);
</script>

{#each items as item (item)}
	<div><li animate:f>{item}</li></div>
{/each}
