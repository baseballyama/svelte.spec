<script>
	let outer = $state(true);
	let inner = $state(false);

	function t(node) {
		return {
			duration: 100,
			css: (t) => `opacity: ${t}`,
			tick: (t) => console.log(`tick ${t}`)
		};
	}
</script>

<button onclick={() => (outer = !outer)}>outer</button>
<button onclick={() => (inner = !inner)}>inner</button>

{#if outer}
	{#if inner}
		<p transition:t onintroend={() => console.log('introend')}></p>
	{/if}
{/if}
