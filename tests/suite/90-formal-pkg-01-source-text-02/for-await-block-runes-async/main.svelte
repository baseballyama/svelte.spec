<script>
	let x = 0;
	if (!x) {
		for await (const i of [1]) x += i;
	}
</script>

<p>text</p>
