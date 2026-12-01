<script>
	let count = $state(0);
	let even = $state(true);
	let odd = $derived.by(() => {
		even = count % 2 === 0;
		return !even;
	});
</script>

<p>{odd}</p>
