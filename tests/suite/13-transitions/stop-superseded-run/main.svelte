<script>
	let outer = $state(true);
	let inner = $state(false);

	function t() {
		return { delay: 100, duration: 1000, css: (t) => `opacity: ${t}`, tick: (t) => console.log('tick', t) };
	}
</script>

<button onclick={() => (outer = !outer)}>outer</button>
<button onclick={() => (inner = !inner)}>inner</button>

{#if outer}
	{#if inner}
		<p transition:t onintroend={() => console.log('introend')} onoutroend={() => console.log('outroend')}></p>
	{/if}
{/if}
