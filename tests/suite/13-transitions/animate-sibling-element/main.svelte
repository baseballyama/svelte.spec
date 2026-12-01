<script>
	function f() {
		return {};
	}
	let items = $state([1, 2]);
</script>

{#each items as item (item)}
	<li animate:f>{item}</li>
	<li>{item}</li>
{/each}
