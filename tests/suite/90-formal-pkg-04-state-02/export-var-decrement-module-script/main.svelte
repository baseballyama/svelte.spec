<script module>
	export var x = $state({ n: 1 });
	{
		class C {
			m() {
				return () => --x;
			}
		}
	}
</script>
