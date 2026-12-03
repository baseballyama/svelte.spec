<script>
	let which = $state(true);
	let a = $state(0);
	let b = $state(0);
	const double = $derived(which ? a * 2 : b * 2);
	function switchToB() {
		which = false;
		// read outside any reaction before the template effect re-runs
		console.log('read ' + double);
	}
</script>

<p>{double}</p>
<button onclick={switchToB}>switch</button>
<button onclick={() => b++}>b</button>
