<script module>
	class C {
		constructor() {
			this.x = {};
			this.x.y = $state({ n: 1 });
		}
	}
	new C();
</script>
