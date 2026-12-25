<script>
	let x = 0;
	async function f() {
		for await (const i of [1]) x += i;
	}
</script>

<p>text</p>
