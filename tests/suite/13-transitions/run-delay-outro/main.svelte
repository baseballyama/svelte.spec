<script>
	let visible = $state(true);

	function t(node) {
		return { delay: 50, duration: 100, css: (t, u) => `opacity: ${t}` };
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p out:t onoutrostart={() => console.log('outrostart')}></p>
{/if}
