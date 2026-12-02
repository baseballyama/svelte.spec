<script>
	function boom() {
		throw new Error('template boom');
	}
</script>

<span>{boom()}</span>
