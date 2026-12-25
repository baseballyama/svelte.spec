<script>
	class C {
		x = () => {
			let y = $state.snapshot({ n: 1 });
			return y;
		};
	}
	new C();
</script>
