<script module>
	class C {
		constructor() {
			this.x = $effect(() => {}), 1;
		}
	}
	new C();
</script>
