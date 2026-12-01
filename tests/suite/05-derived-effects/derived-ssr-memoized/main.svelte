<script>
	let n = $state(2);
	let d = $derived.by(() => {
		console.log('compute');
		return n * 2;
	});
</script>

<p>{d} {d}</p>
