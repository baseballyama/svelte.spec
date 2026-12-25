<script module>
	const o = {
		get a() {
			let x = $state({ n: 1 });
			return x;
		}
	};
	console.log(o);
</script>
