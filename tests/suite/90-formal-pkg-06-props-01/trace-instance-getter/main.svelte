<script>
	class C {
		get a() {
			$inspect.trace();
			return 1;
		}
	}
</script>
