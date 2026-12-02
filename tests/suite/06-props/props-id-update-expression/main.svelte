<script>
	let id = $props.id();
	function f() {
		id += '!';
	}
</script>

<button onclick={f}>{id}</button>
