<script>
	let visible = $state(true);

	function t(node) {
		return {
			delay: 50,
			duration: 100,
			css: (t) => `opacity: ${t}`,
			tick: (t, u) => console.log(`tick ${t} ${u}`)
		};
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p out:t onoutrostart={() => console.log('outrostart')} onoutroend={() => console.log('outroend')}></p>
{/if}
