<script>
	let count = $state(0);
	let other = $state(0);
	let doubled = $derived.by(() => {
		other = count;
		return count * 2;
	});
</script>

<p>{doubled}</p>
