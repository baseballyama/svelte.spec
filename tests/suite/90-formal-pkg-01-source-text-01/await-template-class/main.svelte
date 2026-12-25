<script>
	let x = 0, y;
	$: y = x;
</script>

<p class:a={await x}></p>
