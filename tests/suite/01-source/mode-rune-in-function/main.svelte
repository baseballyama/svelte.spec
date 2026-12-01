<script>
	export let a = 1;
	function f() {
		return $state.snapshot(a);
	}
</script>

<p>{f()}</p>
