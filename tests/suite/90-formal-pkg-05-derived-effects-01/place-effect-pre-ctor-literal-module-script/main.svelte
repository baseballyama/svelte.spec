<script module>
	class C {
		constructor() {
			this['x'] = $effect.pre(() => {});
			this[0] = $effect.pre(() => {});
		}
	}
	new C();
</script>
