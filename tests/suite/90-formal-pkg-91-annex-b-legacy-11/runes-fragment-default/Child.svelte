<svelte:options runes={true} />

<script>
	let n = $state(1);
</script>

<p><slot u={n} w="w1">none</slot></p><p><slot u={n + 10} /></p><slot name="x" /><button onclick={() => { n += 1 }}>x</button>
