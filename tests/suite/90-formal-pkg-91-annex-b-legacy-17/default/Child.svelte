<svelte:options runes={false} />

<script>
	let n = 1;
</script>

<p><slot v={n} w="w" /></p><p><slot v={n + 10} /></p><p><slot name="x" v="not this" /></p><button onclick={() => { n += 1 }}>n</button>
