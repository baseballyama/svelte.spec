<script>
	const o = {
		get a() {
			let x = $state.raw({ n: 1 });
			return x;
		}
	};
	console.log(o);
</script>
