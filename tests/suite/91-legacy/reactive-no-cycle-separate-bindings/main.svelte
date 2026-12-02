<script>
	let x = 1;
	$: a = x + 1;
	$: b = a + 1;
	$: c = a + b;
</script>

<p>{a} {b} {c}</p>
