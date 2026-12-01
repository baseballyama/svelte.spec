<script>
	const o = $state({});
</script>

<button onclick={() => (o.name = 'added')}>add</button>
<p>{o.name === undefined ? 'missing' : o.name}</p>
