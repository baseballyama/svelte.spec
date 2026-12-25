<script module>
	class C {
		a = {};
		constructor() {
			this.a.b = $effect.pre(() => {});
		}
	}
	new C();
</script>
