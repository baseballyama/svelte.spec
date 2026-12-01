<script>
	let visible = $state(false);

	function t(node) {
		return {
			duration: 100,
			tick: (t, u) => console.log(`${node.id} ${t} ${u}`)
		};
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p id="p" transition:t onintrostart={() => console.log('introstart')} onintroend={() => console.log('introend')} onoutrostart={() => console.log('outrostart')} onoutroend={() => console.log('outroend')}></p>
{/if}
