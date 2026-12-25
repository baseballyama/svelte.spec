<script>
	let x = 0, y;
	const f = async () => {
		for await (const i of [1]) {
			x += i;
		}
	};
	$: y = x;
</script>

<p>text</p>
