<script>
	function make() {
		console.log('evaluated');
		return () => {};
	}
</script>

<button onclick={make()} onmyevent={make()} onclickcapture={() => {}}>x</button>
<input onfocus={make()} />
