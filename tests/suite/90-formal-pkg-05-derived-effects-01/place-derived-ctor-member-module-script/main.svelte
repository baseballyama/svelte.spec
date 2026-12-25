<script module>
	class C {
		a = {};
		constructor() {
			this.a.b = $derived(1);
		}
	}
	new C();
</script>
