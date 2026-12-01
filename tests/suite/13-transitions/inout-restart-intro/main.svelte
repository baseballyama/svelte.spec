<script>
	let visible = $state(false);

	function grow(node) {
		return { duration: 100, tick: (t) => console.log(`in ${t}`) };
	}

	function shrink(node) {
		return { duration: 100 };
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p in:grow out:shrink onintroend={() => console.log('introend')}></p>
{/if}
