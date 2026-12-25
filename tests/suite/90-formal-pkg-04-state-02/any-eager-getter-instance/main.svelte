<script>
	const o = {
		get a() {
			let x = $state.eager({ n: 1 });
			return x;
		}
	};
	console.log(o);
</script>
