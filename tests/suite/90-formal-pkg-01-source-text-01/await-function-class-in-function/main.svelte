<script>
	let x = 0, y;
	const f = async () => class {
		[await 1] = 1;
	};
	$: y = x;
</script>

<p>text</p>
