<script>
	let xs = ['a', 'b'];
</script>

{#snippet NaN()}<b>s</b>{/snippet}{@render NaN()}{#each xs as x, NaN}<i>{x + NaN}</i>{/each}{#each xs as NaN}<u>{NaN}</u>{/each}
