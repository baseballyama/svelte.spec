<script>
	let d = $derived(Object(1));
	let e = $derived.by(() => d);
	console.log(() => e);
</script>
