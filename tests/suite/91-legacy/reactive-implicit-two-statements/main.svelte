<script>
	let a = [1];
	let b = [2];
	$: list = a;
	$: list = b;
</script>

<p>{list[0]}</p>
