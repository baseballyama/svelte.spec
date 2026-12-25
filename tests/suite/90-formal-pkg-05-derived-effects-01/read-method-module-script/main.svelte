<script module>
	let d = $derived(Object(1));
	class C {
		m() {
			return d;
		}
	}
	new C();
</script>
