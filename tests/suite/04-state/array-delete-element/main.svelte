<script>
	const list = $state(['a', 'b', 'c']);
</script>

<button onclick={() => delete list[1]}>delete</button>
<p>{list.length} {String(list[1])} {1 in list} {Object.keys(list).join(',')}</p>
