<script>
	class C {
		constructor() {
			const o = {};
			o.x = $state.raw({ n: 1 });
		}
	}
	new C();
</script>
