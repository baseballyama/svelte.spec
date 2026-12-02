<script>
	function first() {
		return Promise.resolve('<p>first test</p>');
	}

	function other() {
		return Promise.resolve('other test');
	}
</script>

<div>
	<div>{@html await first()}</div>
	{await other()}
</div>
