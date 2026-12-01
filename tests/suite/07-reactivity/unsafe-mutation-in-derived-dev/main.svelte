<script>
	let count = $state(0);
	let d = $derived.by(() => {
		count++;
		return count;
	});
</script>

<button onclick={() => { try { d; } catch (e) { console.log(e.message.split('\n')[0]); } }}>read</button>
