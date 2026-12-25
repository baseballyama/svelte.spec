<script>
	class C {
		constructor() {
			const g = () => {
				this.x = $derived.by(() => 1);
			};
			g();
		}
	}
	new C();
</script>
