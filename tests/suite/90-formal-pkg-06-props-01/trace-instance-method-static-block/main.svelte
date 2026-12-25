<script>
	class C {
		m() {
			class D {
				static {
					$inspect.trace();
				}
			}
		}
	}
</script>
