<script module>
	let d = $derived(Object(1));
	let { e = d } = $derived({});
	console.log(() => e);
</script>
