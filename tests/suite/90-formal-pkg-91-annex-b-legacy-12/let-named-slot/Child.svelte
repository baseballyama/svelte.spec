<svelte:options runes={false} />

<script>
	let n = 1;
</script>

<slot v="default" /><hr><slot name="x" v={'x' + n} /><hr><slot name="y" v={'y' + n} o={{ a: [n] }} /><button onclick={() => { n += 1 }}>n</button>
