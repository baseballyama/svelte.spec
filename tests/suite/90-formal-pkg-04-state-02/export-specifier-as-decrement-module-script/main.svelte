<script module>
	let x = $state({ n: 1 });
	{
		class C {
			m() {
				return () => --x;
			}
		}
	}
	export { x as y };
</script>
