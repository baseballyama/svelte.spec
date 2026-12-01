<script>
	let visible = $state(true);

	function t(node) {
		return { duration: 100, css: (t) => `opacity: ${t}` };
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p transition:t onintrostart={() => console.log('introstart')} onintroend={() => console.log('introend')} onoutroend={() => console.log('outroend')}></p>
{/if}
