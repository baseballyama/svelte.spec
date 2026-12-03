<script>
	let a = 1;
	let b = 1;
	let c = 1;
	$: a = c;
	$: b = a;
	$: c = b;
</script>

<p>{a}{b}{c}</p>
