<script>
	let key = 'a';
	const elements = $state({});
	function change() {
		key = 'b';
	}
</script>

<button bind:this={elements[key]} onclick={change}>b</button>
