<script>
	class C {
		x = () => {
			let y = $state.eager({ n: 1 });
			return y;
		};
	}
	new C();
</script>
