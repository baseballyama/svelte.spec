<script>
	let outer = $state(true);
	let inner = $state(true);

	function t() {
		return ({ direction }) => (direction === 'in' ? {} : { duration: 100 });
	}

	function both() {
		outer = true;
		inner = false;
	}
</script>

<button onclick={() => (outer = false)}>hide</button>
<button onclick={both}>both</button>

{#if outer}
	{#if inner}
		<p transition:t|global onintrostart={() => console.log('introstart')} onintroend={() => console.log('introend')} onoutrostart={() => console.log('outrostart')} onoutroend={() => console.log('outroend')}>a</p>
	{/if}
{/if}
