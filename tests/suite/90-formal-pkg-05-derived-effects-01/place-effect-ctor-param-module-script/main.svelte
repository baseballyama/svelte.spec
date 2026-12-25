<script module>
	class C {
		constructor(x = $effect(() => {})) {
			console.log(x);
		}
	}
	new C();
</script>
