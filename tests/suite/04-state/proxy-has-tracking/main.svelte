<script>
	const o = $state({ a: 1 });

	$effect(() => {
		console.log('b' in o);
	});
</script>

<button onclick={() => (o.b = 2)}>add b</button>
<button onclick={() => (o.c = 3)}>add c</button>
<button onclick={() => delete o.b}>delete b</button>
