<script>
	let a = $state(0);
	let b = $state(0);

	$effect(() => {
		if (a === 1) a = 7;
	});

	$effect(() => {
		a;
		b;
		return () => console.log(`teardown ${a} ${b}`);
	});
</script>

<button onclick={() => { b = 2; a = 1; }}>write</button>
