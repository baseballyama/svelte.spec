<svelte:options runes={false} />

<script>
	let n = 1;
</script>

<slot v={n} /><button onclick={() => { n += 1 }}>x</button>
