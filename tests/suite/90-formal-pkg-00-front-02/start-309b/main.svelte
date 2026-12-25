<script>
	let xs = ['a', 'b'];
</script>

{#snippet ゛()}<b>s</b>{/snippet}{@render ゛()}{#each xs as x, ゛}<i>{x + ゛}</i>{/each}{#each xs as ゛}<u>{゛}</u>{/each}
{#snippet ゛1()}<b>s</b>{/snippet}{@render ゛1()}{#each xs as x, ゛1}<i>{x + ゛1}</i>{/each}{#each xs as ゛1}<u>{゛1}</u>{/each}
