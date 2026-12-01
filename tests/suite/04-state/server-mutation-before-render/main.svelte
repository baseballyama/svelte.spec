<script>
	let count = $state(0);
	const list = $state([1]);
	count += 2;
	list.push(2);
</script>

<p>{count} {list.join(',')}</p>
