<script module>
	const b = 'module';
	function read() {
		return b;
	}
</script>

<script>
	const r = () => b;
</script>

<i>{read()}</i><i>{r()}</i><i>{b}</i>
