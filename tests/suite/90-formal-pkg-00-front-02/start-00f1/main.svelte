<script>
	let xs = ['a', 'b'];
</script>

{#snippet ñ()}<b>s</b>{/snippet}{@render ñ()}{#each xs as x, ñ}<i>{x + ñ}</i>{/each}{#each xs as ñ}<u>{ñ}</u>{/each}
{#snippet ñ1()}<b>s</b>{/snippet}{@render ñ1()}{#each xs as x, ñ1}<i>{x + ñ1}</i>{/each}{#each xs as ñ1}<u>{ñ1}</u>{/each}
