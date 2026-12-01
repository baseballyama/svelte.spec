<script>
	let visible = $state(false);

	function t(node) {
		return {
			css: (t, u) => {
				console.log(`css ${t} ${u}`);
				return `opacity: ${t}`;
			},
			tick: (t, u) => console.log(`tick ${t} ${u}`)
		};
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p transition:t onintrostart={() => console.log('introstart')} onintroend={() => console.log('introend')} onoutrostart={() => console.log('outrostart')} onoutroend={() => console.log('outroend')}></p>
{/if}
