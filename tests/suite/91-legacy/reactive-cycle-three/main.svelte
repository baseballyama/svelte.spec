<script>
	let x = 0;
	$: a = c + x;
	$: b = a;
	$: c = b;
</script>

{a}
