<script>
	let items = $state(['x']);
</script>

{#each items as item, a1$}<span>{a1$}</span>{/each}{#each items as item, a‌b}<span>{a‌b}</span>{/each}{#each items as item, a‍b}<span>{a‍b}</span>{/each}{#each items as item, í}<span>{í}</span>{/each}
