<script>
	let count = $state(0);
	let other = $state(0);
	let d = $derived.by(() => {
		other = count;
		return count;
	});
</script>

<p>{d}</p>
