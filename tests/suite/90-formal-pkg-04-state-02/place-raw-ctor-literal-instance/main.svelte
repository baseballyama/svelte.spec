<script>
	class C {
		constructor() {
			this['x'] = $state.raw({ n: 1 });
			this[0] = $state.raw({ n: 1 });
		}
	}
	new C();
</script>
