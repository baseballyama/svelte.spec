<script module>
	let d = $derived(Object(1));
	let e = $state.snapshot(d);
	console.log(e);
</script>
