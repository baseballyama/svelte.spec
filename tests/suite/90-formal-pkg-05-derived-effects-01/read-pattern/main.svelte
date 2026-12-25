<script>
	let { a: [x, ...r], b = 1 } = $derived({ a: [1] });
	console.log(x, b, r);
</script>
