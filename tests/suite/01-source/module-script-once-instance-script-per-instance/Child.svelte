<script module>
	let created = 0;
	export function count() {
		return created;
	}
</script>

<script>
	created += 1;
	const id = created;
</script>

<p>{id}</p>
