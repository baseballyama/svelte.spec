<script>
	function list() {
		return $effect.tracking() ? ['b', 'c', 'a'] : ['a', 'b'];
	}
</script>

<p>{#each list() as x (x)}<i>{x}</i>{:else}<b>empty</b>{/each}</p>
