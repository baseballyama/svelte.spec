<svelte:options immutable />

<script>
	let obj = { n: 1 };
</script>

<button on:click={() => { obj.n = 2; obj = obj; }}>same</button>
<p>{obj.n}</p>
