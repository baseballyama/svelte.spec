<script>
	class C {
		set x(v) {
			this.y = $derived.by(() => 1);
		}
	}
	new C();
</script>
