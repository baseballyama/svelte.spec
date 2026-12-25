<script>
	class C {
		static {
			this.x = $derived.by(() => 1);
		}
	}
	new C();
</script>
