<script>
	let value = $state('1');

	function onkeydown(e) {
		if (e.key === 'ArrowUp') value = String(Number(value) + 1);
	}
</script>

<input bind:value {onkeydown} />
<output>{value}</output>
