<script module>
	class C {
		constructor(x = $effect.pre(() => {})) {
			console.log(x);
		}
	}
	new C();
</script>
