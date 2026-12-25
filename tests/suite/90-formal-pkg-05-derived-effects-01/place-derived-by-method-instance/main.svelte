<script>
	class C {
		m() {
			this.x = $derived.by(() => 1);
		}
	}
	new C();
</script>
