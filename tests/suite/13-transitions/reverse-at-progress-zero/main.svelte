<script>
	let visible = $state(false);

	function t(node) {
		return { duration: 100, css: (t) => `opacity: ${t}` };
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p transition:t onintroend={() => console.log('introend')} onoutrostart={() => console.log('outrostart')} onoutroend={() => console.log('outroend')}></p>
{/if}
