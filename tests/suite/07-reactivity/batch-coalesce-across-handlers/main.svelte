<script>
	let a = $state(0);
	const obj = $state({ b: 0 });
	$effect(() => {
		console.log('effect ' + a + ' ' + obj.b);
	});
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => obj.b++}>b</button>
<p>{a} {obj.b}</p>
