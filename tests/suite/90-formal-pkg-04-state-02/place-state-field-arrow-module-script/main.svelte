<script module>
	class C {
		x = () => {
			let y = $state({ n: 1 });
			return y;
		};
	}
	new C();
</script>
