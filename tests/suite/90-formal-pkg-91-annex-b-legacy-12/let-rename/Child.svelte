<svelte:options runes={false} />

<script>
	let n = 1;
</script>

<p><slot v={n} b="b" class="k" /></p><button onclick={() => { n += 1 }}>n</button>
