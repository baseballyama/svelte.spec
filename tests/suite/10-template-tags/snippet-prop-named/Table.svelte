<script>
	let { rows, header, row } = $props();
</script>

<table>
	<thead><tr>{@render header()}</tr></thead>
	<tbody>
		{#each rows as r}<tr>{@render row(r)}</tr>{/each}
	</tbody>
</table>
