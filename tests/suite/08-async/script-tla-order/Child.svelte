<script>
	let { promise } = $props();

	console.log('before');
	const value = await promise;
	console.log(`after ${value}`);

	let count = $state(0);

	$effect(() => {
		console.log(`effect ${count}`);
	});
</script>

<h1>static</h1>
<button onclick={() => count++}>{value} {count}</button>
