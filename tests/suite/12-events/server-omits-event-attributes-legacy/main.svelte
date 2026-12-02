<script>
	function make() {
		console.log('evaluated');
		return () => {};
	}
	let handler = make;
</script>

<button onclick={make()} onmyevent={handler} onclickcapture="{handler}">x</button>
<custom-el onfoo={make()}></custom-el>
