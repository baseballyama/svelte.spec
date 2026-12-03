<script>
	let n = $state(0);

	$effect(() => {
		console.log('user start ' + n);
		$effect.pre(() => {
			console.log('pre in user ' + n);
		});
		console.log('user end ' + n);
	});
</script>

<button onclick={() => n++}>n</button>
