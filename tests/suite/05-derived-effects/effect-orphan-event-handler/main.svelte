<script>
	function onclick() {
		console.log('before');
		$effect(() => {});
		console.log('after');
	}
</script>

<button {onclick}>go</button>
