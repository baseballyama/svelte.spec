<script>
	const list = $state(['a', 'b', 'c']);
</script>

<button onclick={() => (list.length = 1)}>truncate</button>
<button onclick={() => (list.length = 3)}>extend</button>
<p>{list.length} {String(list[2])} {2 in list}</p>
