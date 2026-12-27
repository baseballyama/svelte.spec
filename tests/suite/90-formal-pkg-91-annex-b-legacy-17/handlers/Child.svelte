<svelte:options runes={false} />

<script>
	let n = 1;
</script>

<div><slot v={n} o={{ n: n + 10 }} /></div><button onclick={() => { n += 1 }}>n</button>
