<script module>
	class C {
		constructor(x = $derived(1)) {
			console.log(x);
		}
	}
	new C();
</script>
