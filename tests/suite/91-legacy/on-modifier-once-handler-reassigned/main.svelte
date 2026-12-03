<script>
	let count = 0;
	let f = () => (count += 1);
	let g = () => (count += 1);
</script>

<button on:click|once={f}>a</button>
<button on:click={() => (f = () => (count += 100))}>swap f</button>
<button on:click|once={g}>b</button>
<button on:click={() => (g = () => (count += 10))}>swap g</button>
<p>{count}</p>
