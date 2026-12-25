<script module>
	class C {
		m() {
			this.x = $effect(() => {});
		}
	}
	new C();
</script>
