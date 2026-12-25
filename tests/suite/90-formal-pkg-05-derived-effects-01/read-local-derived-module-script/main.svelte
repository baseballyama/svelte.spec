<script module>
	let d = $derived(Object(1));
	let e = $derived.by(() => {
		let w = $derived(1);
		console.log(w, d);
		return () => w;
	});
	console.log(() => e);
</script>
