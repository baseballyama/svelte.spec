<script module>
	class C {
		constructor() {
			if (Math.random() > 0.5) this.x = $derived(1);
		}
	}
	new C();
</script>
