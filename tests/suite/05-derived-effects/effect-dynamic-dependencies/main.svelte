<script>
	let condition = $state(true);
	let color = $state('red');
	$effect(() => {
		console.log(condition ? color : 'none');
	});
</script>

<button onclick={() => (condition = !condition)}>toggle</button>
<button onclick={() => (color += '!')}>color</button>
