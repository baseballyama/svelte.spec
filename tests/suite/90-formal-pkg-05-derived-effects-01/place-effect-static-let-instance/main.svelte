<script>
	class C {
		static {
			let x = $effect(() => {});
		}
	}
	new C();
</script>
