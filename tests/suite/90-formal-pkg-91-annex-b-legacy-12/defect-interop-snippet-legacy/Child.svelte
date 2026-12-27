<svelte:options runes={false} />

<script>
	let n = 1;
</script>

<p><slot name="item" v={n} /></p><button onclick={() => { n += 1 }}>x</button>
