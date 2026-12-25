<script module>
	class C {
		constructor() {
			this.x = $effect.pre(() => {}), 1;
		}
	}
	new C();
</script>
