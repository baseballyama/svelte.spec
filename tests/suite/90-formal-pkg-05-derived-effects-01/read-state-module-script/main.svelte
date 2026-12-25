<script module>
	let d = $derived(Object(1));
	let e = $state(d);
	console.log(() => e);
</script>
