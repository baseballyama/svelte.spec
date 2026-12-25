<script module>
	const b = 'module';
	const read = () => b;
</script>

<script>
	let b = 'instance';
	const r = () => b;
</script>

<i>{read()}</i><i>{r()}</i><i>{b}</i>
