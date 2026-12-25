<script module>
	class C {
		set x(v) {
			this.y = $effect(() => {});
		}
	}
	new C();
</script>
