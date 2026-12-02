<script>
	let tag = $state('div');

	function slide(node) {
		return { duration: 500, css: (t) => `opacity: ${t}` };
	}
</script>

<button onclick={() => (tag = tag ? null : 'div')}>toggle</button>
<section>
	<svelte:element this={tag} transition:slide>CONTENT</svelte:element>
</section>
