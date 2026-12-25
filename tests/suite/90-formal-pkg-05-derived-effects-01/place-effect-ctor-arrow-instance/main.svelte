<script>
	class C {
		constructor() {
			const g = () => {
				this.x = $effect(() => {});
			};
			g();
		}
	}
	new C();
</script>
