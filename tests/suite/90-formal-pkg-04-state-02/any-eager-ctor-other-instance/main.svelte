<script>
	class C {
		constructor() {
			const o = {};
			o.x = $state.eager({ n: 1 });
		}
	}
	new C();
</script>
