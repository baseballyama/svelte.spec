<script>
	class C {
		static {
			let x = $state.eager?.({ n: 1 });
		}
	}
	new C();
</script>
