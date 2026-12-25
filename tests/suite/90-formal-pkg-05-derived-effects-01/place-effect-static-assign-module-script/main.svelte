<script module>
	class C {
		static {
			this.x = $effect(() => {});
		}
	}
	new C();
</script>
