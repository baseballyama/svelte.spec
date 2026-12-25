<script module>
	const read = () => typeof b;
</script>

<script>
	let b = () => {};
	const r = () => typeof b;
</script>

<i>{read()}</i><i>{r()}</i><i>{typeof b}</i>
