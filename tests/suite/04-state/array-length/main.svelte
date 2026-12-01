<script>
	const list = $state(['a']);
</script>

<button onclick={() => (list[3] = 'd')}>set</button>
<p>{list.length} {Object.keys(list).join(',')}</p>
