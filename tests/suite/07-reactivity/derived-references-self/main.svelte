<script>
	let count = $state(0);
	let d = $derived.by(() => count + (count > 0 ? d : 0));
	function read() {
		try {
			console.log('value ' + d);
		} catch (e) {
			console.log(e.message.split('\n')[0]);
		}
	}
</script>

<button onclick={read}>read</button>
<button onclick={() => count++}>inc</button>
