<script>
	let a = 1;
	$: console.log('c', c);
	$: c = b * 2;
	$: b = a + 1;
	a = 2;
</script>

<p>{a} {b} {c}</p>
