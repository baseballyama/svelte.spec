<script module>
	class C {
		constructor() {
			{
				this.x = $effect(() => {});
			}
		}
	}
	new C();
</script>
