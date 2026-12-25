<script module>
	class C {
		constructor() {
			{
				this.x = $effect.pre(() => {});
			}
		}
	}
	new C();
</script>
