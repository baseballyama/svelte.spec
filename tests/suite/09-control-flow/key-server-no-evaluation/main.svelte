<script>
	function key() {
		console.log('key');
		return 1;
	}
</script>

{#key key()}<p>content</p>{/key}
