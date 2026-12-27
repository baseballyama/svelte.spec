<svelte:options runes={false} />

<script>
	let o = { b: 0 };
	let l = [];
</script>

<p><slot {o} {l} /></p><button onclick={() => { o = { a: 'a', b: null, c: {} }; l = [5, 6] }}>o</button>
