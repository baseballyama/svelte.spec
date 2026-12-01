<script>
	function get() {
		return $host();
	}
	const host = $host();
</script>

<button onclick={() => $host().remove()}>{get()}{host}</button>
