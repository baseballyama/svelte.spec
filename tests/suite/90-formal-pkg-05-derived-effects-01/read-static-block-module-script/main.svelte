<script module>
	let d = $derived(Object(1));
	class C {
		static {
			console.log(d);
		}
	}
	new C();
</script>
