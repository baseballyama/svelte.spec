<script>
	function g() {
		try {
			return JSON.parse('');
		} catch ($e) {
			return $e;
		}
	}
</script>

<p>{typeof g}</p>
