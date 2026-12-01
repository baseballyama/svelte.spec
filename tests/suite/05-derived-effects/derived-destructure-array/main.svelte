<script>
	let n = $state(1);
	let [x, y, ...others] = $derived.by(() => {
		console.log('compute');
		return [n, n * 2, n * 3, n * 4];
	});
</script>

<button onclick={() => n++}>inc</button>
<output>{x} {y} {others.join('-')}</output>
