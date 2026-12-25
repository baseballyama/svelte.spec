<script>
	class C {
		constructor() {
			this['x'] = $derived.by(() => 1);
			this[0] = $derived.by(() => 1);
		}
	}
	new C();
</script>
