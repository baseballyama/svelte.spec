<script>
	class C {
		constructor() {
			const o = {};
			o.x = $state.snapshot({ n: 1 });
		}
	}
	new C();
</script>
