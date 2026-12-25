<script>
	let { a, b: [c = 1, ...r] } = $derived.by(() => 1);
</script>
