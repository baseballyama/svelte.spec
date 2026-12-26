<svelte:options immutable />
<script>
	let o = { n: 1 };
	const list = [{}];
	list[0].n = 1;
</script>

<p>{o.n}</p>
<p>{list[0].n}</p>
<button on:click={() => { o.n = 2; }}>mutate</button>
