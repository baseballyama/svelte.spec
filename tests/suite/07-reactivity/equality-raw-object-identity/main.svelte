<script>
	let o = $state.raw({ a: 1 });
	$effect(() => {
		console.log('effect ' + o.a);
	});
</script>

<button onclick={() => { o.a = 2; o = o; }}>same object</button>
<button onclick={() => (o = { ...o })}>copy</button>
