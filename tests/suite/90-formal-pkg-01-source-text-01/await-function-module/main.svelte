<script module>
	export async function f() {
		await 1;
	}
</script>

<script>
	let x = 0, y;
	$: y = x;
</script>

<p>text</p>
