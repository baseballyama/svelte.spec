<script>
	function onclick() {
		console.log('before');
		$effect.pending();
		console.log('after');
	}
</script>

<button {onclick}>go</button>
