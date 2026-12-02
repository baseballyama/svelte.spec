<script>
	let power = $state(0);

	$effect(() => {
		if (power !== 5) {
			power += 1;
		}
	});
</script>

<p>{power}</p>
<button onclick={() => (power = 1)}>1</button>
<button onclick={() => (power = 5)}>5</button>
<button onclick={() => (power = 9)}>9</button>
