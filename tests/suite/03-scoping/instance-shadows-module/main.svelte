<script module>
	let x = 'module';
	function moduleX() {
		return x;
	}
</script>

<script>
	let x = 'instance';
</script>

<output>{x} {moduleX()}</output>
