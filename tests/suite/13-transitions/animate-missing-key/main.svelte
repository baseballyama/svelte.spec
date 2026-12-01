<script>
	function f() {
		return {};
	}
	let items = $state([1, 2]);
</script>

{#each items as item}
	<li animate:f>{item}</li>
{/each}
