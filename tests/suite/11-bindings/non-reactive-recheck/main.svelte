<script>
	let p = $state({ a: 'x' });
	let o = $state.raw(p);
</script>

<input bind:value={o.a} />
<button onclick={() => (o = { a: 'y' })}>swap</button>
