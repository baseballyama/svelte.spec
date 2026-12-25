<script>
	let x = 0, y;
	for (const i of await [1]) x += i;
	$: y = x;
</script>

<p>text</p>
