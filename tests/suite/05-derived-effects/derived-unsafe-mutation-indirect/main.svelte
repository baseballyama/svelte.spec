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
</script>

<button onclick={() => d}>read</button>
