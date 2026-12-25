<script>
	let x = 0;
	const f = async () => {
		for await (const i of [1]) x += i;
	};
</script>

<p>text</p>
