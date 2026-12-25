<script module>
	for await (const i of [1]) console.debug(i);
</script>

<script>
	let x = 0, y;
	$: y = x;
</script>

<p>text</p>
