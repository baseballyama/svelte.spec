<script>
	function f() {
		return {};
	}
	let items = $state([1, 2]);
</script>

{#each items as item (item)}
	{#if item}<li animate:f>{item}</li>{/if}
{/each}
