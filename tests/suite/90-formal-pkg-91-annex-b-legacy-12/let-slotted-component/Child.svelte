<svelte:options runes={false} />

<script>
	let n = 1;
</script>

<slot v="default">fallback</slot><hr><slot name="x" v={n} /><hr><slot name="y" v="y" o={{ a: n + 10 }} /><button onclick={() => { n += 1 }}>n</button>
