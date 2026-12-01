<script module>
	let greeting = 'hello';
	function probe() {
		return typeof secret;
	}
</script>

<script>
	let secret = 'instance';
	const fromScript = greeting.toUpperCase();
</script>

<output>{greeting} {fromScript} {secret} {probe()}</output>
