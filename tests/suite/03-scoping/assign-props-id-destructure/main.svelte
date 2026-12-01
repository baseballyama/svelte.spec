<script>
	let id = $props.id();
	function f() {
		[id] = ['x'];
	}
</script>

<button onclick={f}>{id}</button>
