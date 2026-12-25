<script>
	function f() {
		id = 'x';
	}
	let id = $props.id();
</script>

<button onclick={f}>{id}</button>
