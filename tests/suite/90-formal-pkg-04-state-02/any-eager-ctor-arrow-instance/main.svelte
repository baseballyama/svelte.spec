<script>
	class C {
		constructor() {
			const g = () => {
				this.x = $state.eager({ n: 1 });
			};
			g();
		}
	}
	new C();
</script>
