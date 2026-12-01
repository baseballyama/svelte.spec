<script>
	function onclick() {
		try {
			$effect(() => {});
		} catch (e) {
			console.log(e.message.includes('effect_orphan'));
		}
	}
</script>

<button {onclick}>go</button>
