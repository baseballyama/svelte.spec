<script module>
	let created = 0;
</script>

<script>
	created += 1;
	const id = created;
	let local = $state(0);
</script>

<p>{id}</p>
<button onclick={() => local++}>{local}</button>
