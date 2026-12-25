<script module>
	let d = $derived(Object(1));
	let { x = d } = {};
	console.log(x);
</script>
