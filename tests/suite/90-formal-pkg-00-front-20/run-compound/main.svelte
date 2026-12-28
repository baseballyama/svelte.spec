<script>
	let n = 1;
	let total = 0;
	$: total += n;
</script>

<button on:click={() => (n = 5)}>a</button>
<button on:click={() => (total = 100)}>b</button>
<p>{total}</p>
