<script>
	let count = 0;
	$: if (count > 2) {
		console.log('clamp', count);
		count = 2;
	}
</script>

<button on:click={() => (count += 5)}>inc</button>
<p>{count}</p>
