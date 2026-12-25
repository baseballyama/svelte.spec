<script>
	class C {
		m() {
			this.x = $state.eager({ n: 1 });
		}
	}
	new C();
</script>
