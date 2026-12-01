<script>
	let tag = $state('div');

	function t(node, params, { direction }) {
		console.log(node.className);
		return { duration: 100 };
	}
</script>

<button onclick={() => (tag = tag ? null : 'p')}>toggle</button>

<svelte:element this={tag} class="el" transition:t>
	<span class="child" transition:t></span>
</svelte:element>
