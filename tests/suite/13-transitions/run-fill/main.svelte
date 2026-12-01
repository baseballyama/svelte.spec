<script>
	let visible = $state(false);

	function t(node) {
		return { duration: 100, css: (t) => `opacity: ${t * 0.5}` };
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p transition:t onoutroend={(e) => console.log(`outroend ${e.currentTarget.style.opacity} ${e.currentTarget.isConnected}`)}></p>
{/if}
