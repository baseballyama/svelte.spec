<script module>
	class C {
		constructor() {
			if (Math.random() > 0.5) this.x = $effect.pre(() => {});
		}
	}
	new C();
</script>
