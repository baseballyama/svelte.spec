<script>
	let x = $state({ count: 0 });

	$inspect({ x }, [x]).with((type, a, b) => {
		console.log(type, JSON.stringify(a), JSON.stringify(b));
	});
</script>

<button onclick={() => x.count++}>{x.count}</button>
