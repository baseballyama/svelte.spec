<script>
	let xs = ['a', 'b'];
</script>

{#snippet of()}<b>s</b>{/snippet}{@render of()}{#each xs as x, of}<i>{x + of}</i>{/each}{#each xs as of}<u>{of}</u>{/each}{#each xs as of}<p {of}></p>{/each}
