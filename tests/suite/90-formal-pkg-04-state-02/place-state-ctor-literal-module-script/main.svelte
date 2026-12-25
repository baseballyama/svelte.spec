<script module>
	class C {
		constructor() {
			this['x'] = $state({ n: 1 });
			this[0] = $state({ n: 1 });
		}
	}
	new C();
</script>
