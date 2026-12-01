<script>
	let count = $state(0);

	function log() {
		$inspect(count);
	}
</script>

<button onclick={log}>inspect</button>
