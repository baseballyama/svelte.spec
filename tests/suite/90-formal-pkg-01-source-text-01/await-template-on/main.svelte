<script>
	let x = 0, y;
	$: y = x;
</script>

<p on:click={await x}></p>
