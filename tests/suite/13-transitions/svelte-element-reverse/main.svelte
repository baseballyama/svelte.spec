<script>
	let tag = $state('div');

	function fade(node) {
		return { duration: 100, css: (t) => `opacity: ${t}` };
	}
</script>

<button onclick={() => (tag = null)}>null</button>
<button onclick={() => (tag = 'div')}>div</button>
<button onclick={() => (tag = 'p')}>p</button>
<section><svelte:element this={tag} transition:fade>CONTENT</svelte:element></section>
