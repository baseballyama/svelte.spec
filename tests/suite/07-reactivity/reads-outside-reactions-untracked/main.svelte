<script>
	let count = $state(0);
	let other = $state(0);
	const initial = count;
	$effect(() => {
		other;
		console.log('effect');
	});
	function handler() {
		console.log('handler read ' + count);
		other++;
	}
</script>

<button onclick={handler}>read</button>
<button onclick={() => count++}>inc</button>
<p>{initial}</p>
