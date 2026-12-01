<script>
	function list() {
		return $effect.tracking() ? [] : ['x'];
	}
</script>

<p>{#each list() as x}<i>{x}</i>{:else}<b>empty</b>{/each}</p>
<p>{#each list() as x}<i>{x}</i>{/each}</p>
