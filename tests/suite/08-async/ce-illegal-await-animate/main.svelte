<script>
	function flip(node, rects, params) {
		return {};
	}
</script>

{#each [1, 2] as item (item)}
	<div animate:flip={await Promise.resolve({})}>{item}</div>
{/each}
