<script>
	class C {
		a = {};
		constructor() {
			this.a.b = $derived.by(() => 1);
		}
	}
	new C();
</script>
