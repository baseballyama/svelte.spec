<script>
	let x = 0, y;
	for await (const i of await [1]) x += i;
	$: y = x;
</script>

<p>text</p>
