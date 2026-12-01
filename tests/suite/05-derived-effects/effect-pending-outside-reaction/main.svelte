<script>
	function onclick() {
		try {
			$effect.pending();
		} catch (e) {
			console.log(e.message.includes('effect_pending_outside_reaction'));
		}
	}
</script>

<button {onclick}>go</button>
