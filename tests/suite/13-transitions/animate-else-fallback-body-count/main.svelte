<script>
	function f() {
		return {};
	}
	let items = $state([1, 2]);
</script>

{#each items as item (item)}
	<li>{item}</li>
	<li>{item}</li>
{:else}
	<p animate:f>empty</p>
{/each}
