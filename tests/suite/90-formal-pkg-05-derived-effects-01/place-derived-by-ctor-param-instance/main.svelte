<script>
	class C {
		constructor(x = $derived.by(() => 1)) {
			console.log(x);
		}
	}
	new C();
</script>
