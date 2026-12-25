<script module>
	const read = () => typeof b;
</script>

<script>
	const { a: [b = () => {}] } = { a: [] };
	const r = () => typeof b;
</script>

<i>{read()}</i><i>{r()}</i><i>{typeof b}</i>
