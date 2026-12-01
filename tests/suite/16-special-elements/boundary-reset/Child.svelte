<script>
	let { broken } = $props();
	let local = $state(0);
	console.log('init');
	function check(b) {
		if (b) throw new Error('broken');
		return local;
	}
</script>

<button onclick={() => local++}>{check(broken)}</button>
