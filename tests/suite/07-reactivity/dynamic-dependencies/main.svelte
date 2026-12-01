<script>
	let useA = $state(true);
	let a = $state(0);
	let b = $state(0);
	$effect(() => {
		console.log(useA ? 'a ' + a : 'b ' + b);
	});
</script>

<button onclick={() => useA = !useA}>toggle</button>
<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>
