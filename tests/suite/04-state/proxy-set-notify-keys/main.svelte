<script>
	const o = $state({ a: 1 });
</script>

<button onclick={() => (o.b = 2)}>add</button>
<button onclick={() => delete o.b}>delete</button>
<p>{Object.keys(o).join(',')} {'b' in o} {JSON.stringify(o)}</p>
