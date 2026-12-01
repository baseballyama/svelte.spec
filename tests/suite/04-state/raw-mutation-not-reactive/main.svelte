<script>
	let list = $state.raw([1]);
</script>

<button onclick={() => list.push(list.length + 1)}>push</button>
<button onclick={() => (list = [...list])}>reassign</button>
<p>{list.join(',')}</p>
