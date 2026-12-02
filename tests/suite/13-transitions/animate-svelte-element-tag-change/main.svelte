<script>
	let things = $state([1, 2, 3, 4, 5]);
	let tag = $state('div');

	function flip(node, { from, to }) {
		const dy = from.top - to.top;
		return { duration: 100, css: (t, u) => `transform: translate(0px, ${u * dy}px)` };
	}
</script>

<button onclick={() => { things = [5, 2, 3, 4, 1]; tag = 'p'; }}>both</button>
<button onclick={() => (tag = 'span')}>tag</button>

<section>
	{#each things as thing (thing)}
		<svelte:element this={tag} id="i{thing}" animate:flip>{thing}</svelte:element>
	{/each}
</section>
