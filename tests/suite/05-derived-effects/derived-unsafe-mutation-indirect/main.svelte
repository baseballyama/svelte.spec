<script>
	let count = $state(0);
	let other = $state(0);
	function bump() {
		other++;
	}
	let d = $derived.by(() => {
		bump();
		return count;
	});
	function read() {
		try {
			d;
		} catch (e) {
			console.log(e.message.includes('state_unsafe_mutation'));
		}
	}
</script>

<button onclick={read}>read</button>
