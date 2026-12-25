<script module>
	class C {
		set x(v) {
			this.y = $effect.pre(() => {});
		}
	}
	new C();
</script>
