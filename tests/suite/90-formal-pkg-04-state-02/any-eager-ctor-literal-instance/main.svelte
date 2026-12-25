<script>
	class C {
		constructor() {
			this['x'] = $state.eager({ n: 1 });
			this[0] = $state.eager({ n: 1 });
		}
	}
	new C();
</script>
