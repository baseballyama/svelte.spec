<svelte:options runes={false} />

<script>
	let l = [1, 2, 3];
</script>

<p><slot {l} /></p><button onclick={() => { l = [4] }}>x</button>
