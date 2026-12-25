<script module>
	let d = $derived(Object(1));
	class C {
		[d] = 1;
	}
	new C();
</script>
