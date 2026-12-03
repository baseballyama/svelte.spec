<script>
	let visible = $state(true);

	function t(node) {
		return {
			delay: 20,
			duration: 100,
			css: (t) => `opacity: ${t}`,
			tick: (t) => console.log(`tick ${t}`)
		};
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p transition:t onintrostart={() => console.log('introstart')}></p>
{/if}
