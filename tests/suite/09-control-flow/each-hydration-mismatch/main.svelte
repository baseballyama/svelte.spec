<script>
	function list() {
		return $effect.tracking() ? ['a', 'b'] : [];
	}
</script>

<output>{#each list() as item}<i>{item}</i>{:else}<b>empty</b>{/each}</output>
