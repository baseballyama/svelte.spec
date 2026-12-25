<script>
	const o = {
		get a() {
			let x = $state.snapshot({ n: 1 });
			return x;
		}
	};
	console.log(o);
</script>
