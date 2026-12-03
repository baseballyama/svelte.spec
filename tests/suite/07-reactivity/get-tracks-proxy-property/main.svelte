<script>
	const obj = $state({ a: 0, b: 0 });
	$effect(() => {
		console.log('a ' + obj.a);
	});
</script>

<button onclick={() => obj.b++}>b</button>
<button onclick={() => obj.a++}>a</button>
