<script>
	let x = 0, y;
	class A {
		async m() {
			await 1;
		}
		f = async () => await 1;
	}
	$: y = x;
</script>

<p>text</p>
