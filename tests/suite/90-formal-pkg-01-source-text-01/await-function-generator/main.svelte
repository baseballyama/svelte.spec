<script>
	let x = 0, y;
	async function* f() {
		yield await 1;
	}
	$: y = x;
</script>

<p>text</p>
