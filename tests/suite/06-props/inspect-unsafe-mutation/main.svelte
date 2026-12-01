<script>
	let a = $state(0);
	let b = $state(0);

	$inspect(a).with((type, value) => {
		if (value > 0) b++;
	});
</script>

<button onclick={() => a++}>{a} {b}</button>
