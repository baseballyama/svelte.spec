<script>
	let n = $state(0);
	$effect(() => {
		console.log('effect', n);
	});
</script>

<button onclick={() => { n++; console.log('written'); }}>inc</button>
