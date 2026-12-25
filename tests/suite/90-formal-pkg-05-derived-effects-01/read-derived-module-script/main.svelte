<script module>
	let d = $derived(Object(1));
	let e = $derived(d + 1);
	console.log(() => e);
</script>
