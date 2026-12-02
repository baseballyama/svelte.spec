<script>
	let props = $props();

	function attempt() {
		try {
			props.a = 'changed';
			console.log('no error');
		} catch (e) {
			console.log(e instanceof TypeError);
		}
		console.log(props.a);
	}
</script>

<button onclick={attempt}>{props.a}</button>
