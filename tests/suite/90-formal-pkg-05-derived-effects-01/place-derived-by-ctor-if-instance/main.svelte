<script>
	class C {
		constructor() {
			if (Math.random() > 0.5) this.x = $derived.by(() => 1);
		}
	}
	new C();
</script>
