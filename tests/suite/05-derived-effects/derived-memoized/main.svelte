<script>
	let n = $state(1);
	let d = $derived.by(() => {
		console.log('compute');
		return n * 2;
	});
</script>

<button onclick={() => n++}>inc</button>
<output>{d} {d} {d}</output>
