<script>
	class C {
		static {
			let x = $state.snapshot?.({ n: 1 });
		}
	}
	new C();
</script>
