<script module>
	class C {
		a = {};
		constructor() {
			this.a.b = $effect(() => {});
		}
	}
	new C();
</script>
