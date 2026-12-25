<script>
	class C {
		constructor() {
			true && (this.x = $state.eager({ n: 1 }));
		}
	}
	new C();
</script>
