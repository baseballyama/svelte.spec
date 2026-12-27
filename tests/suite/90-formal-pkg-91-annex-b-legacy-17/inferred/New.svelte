<svelte:options runes={true} />

<script>
	let n = $state(1);
</script>

<p><slot v={n} /></p><button onclick={() => { n += 1 }}>x</button>
