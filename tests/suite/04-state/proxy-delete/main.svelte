<script>
	const object = { name: 'x', other: 1 };
	const o = $state(object);
</script>

<button onclick={() => delete o.name}>delete</button>
<p>{o.name} {'name' in o} {Object.keys(o).join(',')} {object.name}</p>
