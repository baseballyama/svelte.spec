<script>
	let xs = ['a', 'b'];
</script>

{#snippet ª()}<b>s</b>{/snippet}{@render ª()}{#each xs as x, ª}<i>{x + ª}</i>{/each}{#each xs as ª}<u>{ª}</u>{/each}
{#snippet ª1()}<b>s</b>{/snippet}{@render ª1()}{#each xs as x, ª1}<i>{x + ª1}</i>{/each}{#each xs as ª1}<u>{ª1}</u>{/each}
