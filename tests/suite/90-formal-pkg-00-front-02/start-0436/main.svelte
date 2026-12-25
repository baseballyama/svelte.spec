<script>
	let xs = ['a', 'b'];
</script>

{#snippet ж()}<b>s</b>{/snippet}{@render ж()}{#each xs as x, ж}<i>{x + ж}</i>{/each}{#each xs as ж}<u>{ж}</u>{/each}
{#snippet ж1()}<b>s</b>{/snippet}{@render ж1()}{#each xs as x, ж1}<i>{x + ж1}</i>{/each}{#each xs as ж1}<u>{ж1}</u>{/each}
