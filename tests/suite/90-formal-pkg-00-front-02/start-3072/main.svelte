<script>
	let xs = ['a', 'b'];
</script>

{#snippet ひ()}<b>s</b>{/snippet}{@render ひ()}{#each xs as x, ひ}<i>{x + ひ}</i>{/each}{#each xs as ひ}<u>{ひ}</u>{/each}
{#snippet ひ1()}<b>s</b>{/snippet}{@render ひ1()}{#each xs as x, ひ1}<i>{x + ひ1}</i>{/each}{#each xs as ひ1}<u>{ひ1}</u>{/each}
