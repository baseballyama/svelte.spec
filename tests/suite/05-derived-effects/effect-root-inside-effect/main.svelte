<script>
	let a = $state(0);
	let b = $state(0);
	$effect(() => {
		const x = a;
		$effect.root(() => {
			$effect(() => {
				console.log('root ' + x + ' sees ' + b);
			});
		});
	});
</script>

<button onclick={() => a++}>a</button>
<button onclick={() => b++}>b</button>
