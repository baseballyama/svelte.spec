<script>
	let on = $state(true);
	function attachment(node) {
		console.log('attach');
		return () => console.log('cleanup');
	}
</script>

<button onclick={() => (on = !on)}>toggle</button>
<div {@attach on && attachment}></div>
