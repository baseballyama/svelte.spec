<script>
	let s = $state(0);
	let t = $state(0);

	$effect(() => {
		s;
		return () => {
			t = 5;
		};
	});

	$effect(() => {
		if (s > 0) t = 6;
	});

	$effect(() => {
		s;
		return () => console.log(`${s} ${t}`);
	});
</script>

<button onclick={() => s++}>s</button>
