<script module>
	class C {
		set x(v) {
			this.y = $derived(1);
		}
	}
	new C();
</script>
