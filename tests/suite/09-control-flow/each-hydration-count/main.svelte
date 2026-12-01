<script>
	function more() {
		return $effect.tracking() ? ['a', 'b', 'c'] : ['a'];
	}

	function fewer() {
		return $effect.tracking() ? ['a'] : ['a', 'b', 'c'];
	}
</script>

<p>{#each more() as x}<i>{x}</i>{/each}</p>
<p>{#each more() as x (x)}<i>{x}</i>{/each}</p>
<p>{#each fewer() as x}<i>{x}</i>{/each}</p>
<p>{#each fewer() as x (x)}<i>{x}</i><b>{x}</b>{/each}</p>
