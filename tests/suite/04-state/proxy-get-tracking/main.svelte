<script>
	const o = $state({ a: 0, b: 0 });

	$effect(() => {
		console.log(`a ${o.a}`);
	});
</script>

<button onclick={() => o.a++}>a</button>
<button onclick={() => o.b++}>b</button>
<p>{o.b}</p>
