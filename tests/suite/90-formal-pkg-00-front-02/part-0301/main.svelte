<script>
	let xs = ['a', 'b'];
</script>

{#snippet á()}<b>s</b>{/snippet}{@render á()}{#each xs as x, á}<i>{x + á}</i>{/each}{#each xs as á}<u>{á}</u>{/each}
{#snippet áb()}<b>s</b>{/snippet}{@render áb()}{#each xs as x, áb}<i>{x + áb}</i>{/each}{#each xs as áb}<u>{áb}</u>{/each}
