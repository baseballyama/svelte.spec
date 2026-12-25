<script module>
	class C {
		constructor() {
			this['x'] = $derived(1);
			this[0] = $derived(1);
		}
	}
	new C();
</script>
