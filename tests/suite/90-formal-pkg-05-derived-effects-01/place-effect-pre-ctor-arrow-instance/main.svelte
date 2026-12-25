<script>
	class C {
		constructor() {
			const g = () => {
				this.x = $effect.pre(() => {});
			};
			g();
		}
	}
	new C();
</script>
