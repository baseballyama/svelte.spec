<script module>
	const read = () => typeof b;
</script>

<script>
	const b = 'instance';
	const r = () => b;
</script>

<i>{read()}</i><i>{r()}</i><i>{b}</i>
