<script>
	let n = $state(0);
	let d = $derived(n);
	$effect(() => {
		console.log('effect', d);
	});
</script>

<button onclick={() => (d = 5)}>assign</button>
<button onclick={() => (d = 5)}>assign same</button>
