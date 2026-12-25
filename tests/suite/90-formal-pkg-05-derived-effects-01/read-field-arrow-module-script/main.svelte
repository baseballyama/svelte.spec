<script module>
	let d = $derived(Object(1));
	class C {
		x = () => d;
	}
	new C();
</script>
