<script>
	let visible = $state(false);

	function t(node) {
		return { duration: 100, css: (t) => `opacity: ${t}`, tick: (t) => console.log(`tick ${t}`) };
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p transition:t onintroend={() => console.log('introend')} onoutroend={() => console.log('outroend')}></p>
{/if}
