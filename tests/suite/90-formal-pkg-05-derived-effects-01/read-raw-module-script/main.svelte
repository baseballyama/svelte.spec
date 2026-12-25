<script module>
	let d = $derived(Object(1));
	let e = $state.raw(d);
	console.log(() => e);
</script>
