<script>
	function f() {
		return {};
	}
	let items = $state([1, 2]);
</script>

{#each items as item (item)}
	<!-- comment -->
	{@const double = item * 2}
	&nbsp;
	<li animate:f={double}>{item}</li>
{/each}
{#each items as item (item)}
	{const triple = item * 3}
	<li animate:f={triple}>{item}</li>
{/each}
