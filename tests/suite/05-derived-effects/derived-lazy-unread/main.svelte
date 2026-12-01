<script>
	let n = $state(1);
	let d = $derived.by(() => {
		console.log('compute');
		return n * 2;
	});
</script>

<button onclick={() => console.log(d)}>read</button>
