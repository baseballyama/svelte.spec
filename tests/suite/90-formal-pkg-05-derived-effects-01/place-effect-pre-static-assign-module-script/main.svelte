<script module>
	class C {
		static {
			this.x = $effect.pre(() => {});
		}
	}
	new C();
</script>
