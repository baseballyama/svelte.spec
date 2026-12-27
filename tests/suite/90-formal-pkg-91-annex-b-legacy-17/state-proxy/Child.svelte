<svelte:options runes={true} />

<script>
	let o = $state({ n: 1, k: [1] });
</script>

<p><slot {o} /></p><button onclick={() => { o.n += 1 }}>n</button><button onclick={() => { o.k[0] = 5 }}>k</button>
