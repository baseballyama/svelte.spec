<svelte:options runes={false} />

<script>
	let n = 1;
</script>

<p><slot v={n} /></p><button onclick={() => { n += 1 }}>x</button>
