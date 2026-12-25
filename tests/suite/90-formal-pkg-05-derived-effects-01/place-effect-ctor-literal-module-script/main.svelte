<script module>
	class C {
		constructor() {
			this['x'] = $effect(() => {});
			this[0] = $effect(() => {});
		}
	}
	new C();
</script>
