<script>
	let n = $state(0);
	let x = $state(0);
	$effect(() => {
		const v = n;
		$effect.root(() => {
			$effect(() => {
				console.log('root child ' + v);
				return () => console.log('root child teardown ' + v);
			});
		});
		return () => console.log('C teardown ' + v);
	});
	let d = $derived.by(() => {
		const v = x;
		$effect.root(() => {
			$effect(() => {
				console.log('derived root child ' + v);
				return () => console.log('derived root child teardown ' + v);
			});
		});
		return v;
	});
</script>

<p>{d}</p>
<button onclick={() => n++}>n</button>
<button onclick={() => x++}>x</button>
