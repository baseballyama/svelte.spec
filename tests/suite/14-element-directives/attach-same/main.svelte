<script>
	let count = $state(0);
	function attachment(node) {
		console.log('attach');
		return () => console.log('cleanup');
	}
	function pick(n) {
		console.log('evaluated', n);
		return attachment;
	}
</script>

<button onclick={() => count++}>inc</button>
<div {@attach pick(count)}></div>
