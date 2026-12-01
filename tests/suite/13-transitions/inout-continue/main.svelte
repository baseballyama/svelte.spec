<script>
	let visible = $state(false);

	function grow(node) {
		return { duration: 100, tick: (t) => console.log(`in ${t}`) };
	}

	function shrink(node) {
		return { duration: 100, tick: (t) => console.log(`out ${t}`) };
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p in:grow out:shrink onintroend={() => console.log('introend')} onoutroend={() => console.log('outroend')}></p>
{/if}
