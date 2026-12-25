<script>
	let x;
	$: x = await Promise.resolve(1);
</script>

<p>x</p>
