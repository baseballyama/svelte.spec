<script>
	let num = 1;
	$: max = Math.max(num, max || 0);
</script>

<input type="number" bind:value={num} />
<p>{num} / {max}</p>
