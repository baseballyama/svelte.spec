<script module>
	class C {
		constructor() {
			const g = () => {
				this.x = $derived(1);
			};
			g();
		}
	}
	new C();
</script>
