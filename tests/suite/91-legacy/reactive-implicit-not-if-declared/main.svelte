<script>
	let total = 10;
	let n = 1;
	$: total = n * 2;
</script>

<button on:click={() => n++}>{total}</button>
