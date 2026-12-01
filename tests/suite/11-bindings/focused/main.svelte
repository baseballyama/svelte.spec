<script>
	let focused = $state('initial');
	let log = $state([]);
</script>

<input bind:focused />
<button bind:focused={null, (v) => log.push(v)}>b</button>
<output>{focused} {log.join(',')}</output>
