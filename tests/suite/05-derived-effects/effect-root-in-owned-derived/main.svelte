<script>
	let n = $state(0);
	let stops = [];
	let d = $derived.by(() => {
		const value = n;
		stops.push(
			$effect.root(() => {
				$effect(() => {
					console.log('root effect', value);
					return () => console.log('root teardown', value);
				});
			})
		);
		return value;
	});
</script>

<p>{d}</p>
<button onclick={() => n++}>inc</button>
<button onclick={() => stops.forEach((stop) => stop())}>stop</button>
