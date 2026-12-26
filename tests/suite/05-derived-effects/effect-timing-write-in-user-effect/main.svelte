<script>
	let n = $state(0);
	let m = $state(0);

	$effect(() => {
		m = n;
	});

	$effect(() => {
		console.log(`m ${m}, document ${document.querySelector('p').textContent}`);
	});
</script>

<p>{m}</p>
<button
	onclick={() => {
		n++;
		m = 5;
	}}>x</button>
