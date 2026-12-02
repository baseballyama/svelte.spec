<script>
	let visible = $state(false);

	function t(node) {
		return {
			delay: 50,
			css: (t, u) => `opacity: ${t}`,
			tick: (t, u) => console.log(`tick ${t} ${u}`)
		};
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p in:t onintrostart={() => console.log('introstart')} onintroend={() => console.log('introend')}></p>
{/if}
