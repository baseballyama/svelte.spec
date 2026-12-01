<script>
	let { a, ...rest } = $props();

	function f() {
		return [rest['$$events'], rest.$foo, a.$$x];
	}
</script>

<p>{f().length}</p>
