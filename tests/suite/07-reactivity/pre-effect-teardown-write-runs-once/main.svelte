<script>
	let s = $state(3);
	let t = $state(0);

	$effect.pre(() => {
		console.log(`run ${s} ${t}`);
		return () => {
			if (t === 0) s = 4;
		};
	});
</script>

<button onclick={() => (t = 1)}>t</button>
