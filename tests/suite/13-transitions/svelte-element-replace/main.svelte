<script>
	let tag = $state('div');

	function t(node, params, { direction }) {
		console.log(`${node.tagName.toLowerCase()} ${node.className}`);
		return { duration: 100 };
	}
</script>

<button onclick={() => (tag = 'section')}>section</button>

<svelte:element this={tag} class="el" transition:t|global>
	<span class="child" transition:t|global></span>
</svelte:element>
