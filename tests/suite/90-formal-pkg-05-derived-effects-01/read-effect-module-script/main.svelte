<script module>
	let d = $derived(Object(1));
	$effect(() => {
		console.log(d);
	});
</script>
