<script>
	class C {
		constructor() {
			const g = () => {
				this.x = $state.raw({ n: 1 });
			};
			g();
		}
	}
	new C();
</script>
