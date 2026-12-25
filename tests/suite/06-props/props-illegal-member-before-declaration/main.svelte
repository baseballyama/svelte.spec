<script>
	function f() {
		return rest.$$slots;
	}
	let { ...rest } = $props();
</script>

<p>{typeof f}</p>
