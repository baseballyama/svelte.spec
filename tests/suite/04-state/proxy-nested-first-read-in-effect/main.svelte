<script>
	const p = $state({ a: [1, 2, 3] });
	$effect(() => {
		console.log('len ' + p.a.length);
	});
</script>

<button onclick={() => p.a.push(4)}>push</button>
