<svelte:options customElement="x-host-ok" />

<script>
	function get() {
		return $host();
	}
</script>

<p>{get()}</p>
