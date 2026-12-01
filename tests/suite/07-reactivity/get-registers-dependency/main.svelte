<script>
	let a = $state(0);
	let b = $state(0);
	$effect(() => {
		console.log('a ' + a);
	});
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>
