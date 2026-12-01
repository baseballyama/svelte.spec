<script>
	let a = $state([]);
	let b = $state([]);
</script>

<input type="checkbox" bind:group={a} value="1" />
<input type="checkbox" bind:group={b} value="2" />
<input type="checkbox" bind:group={a} value="3" />
<output>{a.join(',')}|{b.join(',')}</output>
