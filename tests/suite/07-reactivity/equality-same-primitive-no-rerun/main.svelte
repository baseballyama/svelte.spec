<script>
	let count = $state(1);
	let label = $state.raw('a');
	$effect(() => {
		console.log('count ' + count);
	});
	$effect(() => {
		console.log('label ' + label);
	});
</script>

<button onclick={() => { count = 1; label = 'a'; }}>same</button>
<button onclick={() => { count = 2; }}>different</button>
