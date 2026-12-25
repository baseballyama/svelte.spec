<script module>
	class C {
		m() {
			this.x = $effect.pre(() => {});
		}
	}
	new C();
</script>
