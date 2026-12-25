<script module>
	const { a: [b = () => {}] } = { a: [] };
	const read = () => typeof b;
</script>

<script>
	const r = () => typeof b;
</script>

<i>{read()}</i><i>{r()}</i><i>{typeof b}</i>
