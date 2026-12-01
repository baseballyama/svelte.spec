<script>
	let n = $state(NaN);
	let runs = 0;
	$effect(() => {
		n;
		console.log('run ' + ++runs);
	});
</script>

<button onclick={() => { n = NaN; }}>nan</button>
