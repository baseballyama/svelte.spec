<script>
	class Box {
		v = $state(0);
	}
	let box;
	$effect(() => {
		box = new Box();
		console.log('A');
		$effect(() => {
			console.log('A1 box ' + box.v);
		});
	});
</script>

<button onclick={() => box.v++}>x</button>
