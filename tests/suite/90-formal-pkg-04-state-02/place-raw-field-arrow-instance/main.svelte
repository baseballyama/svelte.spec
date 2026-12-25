<script>
	class C {
		x = () => {
			let y = $state.raw({ n: 1 });
			return y;
		};
	}
	new C();
</script>
