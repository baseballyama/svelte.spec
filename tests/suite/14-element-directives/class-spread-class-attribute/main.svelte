<script>
	let focused = $state(false);
	let n = 0;
	function get_rest() {
		console.log('get_rest', ++n);
		return { 'data-rest': 'true' };
	}
</script>

<button onclick={() => (focused = !focused)}>focus</button>
<input class:dark={true} class={focused ? 'focused' : ''} {...get_rest()} />
