<script>
	class C {
		m() {
			this.x = $state.raw({ n: 1 });
		}
	}
	new C();
</script>
