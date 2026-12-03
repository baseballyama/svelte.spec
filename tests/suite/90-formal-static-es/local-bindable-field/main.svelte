<script>
	let { a = $bindable() } = $props();
	class C {
		x = a;
	}
</script>
