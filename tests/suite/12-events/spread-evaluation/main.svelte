<script>
	let id = $state(1);
	function make(n) {
		console.log('make', n);
		return () => console.log('handler', n);
	}
</script>

<button {...{}} onclick={make(id)}>x</button>
<button onclick={() => id++}>next</button>
