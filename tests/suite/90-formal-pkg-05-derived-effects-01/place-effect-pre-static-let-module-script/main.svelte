<script module>
	class C {
		static {
			let x = $effect.pre(() => {});
		}
	}
	new C();
</script>
