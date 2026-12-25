<script>
	class C {
		static {
			let x = $derived.by(() => 1);
		}
	}
	new C();
</script>
