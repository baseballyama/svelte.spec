<script>
	class C {
		constructor() {
			const g = () => {
				this.x = $state.snapshot({ n: 1 });
			};
			g();
		}
	}
	new C();
</script>
