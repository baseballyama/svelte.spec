<script>
	let n = $state(0);
	let a = $derived(n);
	let b = $derived.by(() => {
		a = 5;
		return n;
	});
	function read() {
		try {
			b;
		} catch (e) {
			console.log(e.message.includes('state_unsafe_mutation'));
		}
	}
</script>

<button onclick={read}>read</button>
