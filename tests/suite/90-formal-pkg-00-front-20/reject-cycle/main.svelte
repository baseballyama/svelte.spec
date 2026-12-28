<script>
	let a;
	let b;
	$: a = b;
	$: b = a;
</script>

<p>{a}</p>
