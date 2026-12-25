<script>
	class C {
		constructor() {
			const g = () => {
				this.x = $state({ n: 1 });
			};
			g();
		}
	}
	new C();
</script>
