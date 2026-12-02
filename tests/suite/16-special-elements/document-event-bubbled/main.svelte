<script>
	let log = $state([]);
</script>

<svelte:document onkeydown={(e) => log.push(e.key + ':' + (e.currentTarget === document))} />
<input />
<output>{log.join(',')}</output>
