<script>
	let x = 0, y;
	async function f() {
		for await (const i of [1]) x += i;
	}
	$: y = x;
</script>

<p>text</p>
