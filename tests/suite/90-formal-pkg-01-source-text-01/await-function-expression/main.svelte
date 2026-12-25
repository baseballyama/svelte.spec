<script>
	let x = 0, y;
	const f = async function () {
		if (x) await 1;
	};
	$: y = x;
</script>

<p>text</p>
