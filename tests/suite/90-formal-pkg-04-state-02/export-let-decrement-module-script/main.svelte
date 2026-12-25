<script module>
	export let x = $state({ n: 1 });
	{
		class C {
			m() {
				return () => --x;
			}
		}
	}
</script>
