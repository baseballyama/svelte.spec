<script>
	let tag = $state('div');

	function t(node) {
		console.log(`intro ${node.className}`);
		return { duration: 100 };
	}
</script>

<button onclick={() => (tag = 'section')}>section</button>

<svelte:element this={tag}>
	<p class="child" in:t></p>
	<svelte:element this={'b'}></svelte:element>
</svelte:element>
