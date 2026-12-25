<script>
	class C {
		constructor() {
			this['x'] = $state.snapshot({ n: 1 });
			this[0] = $state.snapshot({ n: 1 });
		}
	}
	new C();
</script>
