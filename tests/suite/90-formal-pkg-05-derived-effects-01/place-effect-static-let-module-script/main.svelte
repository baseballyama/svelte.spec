<script module>
	class C {
		static {
			let x = $effect(() => {});
		}
	}
	new C();
</script>
