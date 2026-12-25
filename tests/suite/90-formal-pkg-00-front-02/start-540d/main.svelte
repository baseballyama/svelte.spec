<script>
	let xs = ['a', 'b'];
</script>

{#snippet 名()}<b>s</b>{/snippet}{@render 名()}{#each xs as x, 名}<i>{x + 名}</i>{/each}{#each xs as 名}<u>{名}</u>{/each}
{#snippet 名1()}<b>s</b>{/snippet}{@render 名1()}{#each xs as x, 名1}<i>{x + 名1}</i>{/each}{#each xs as 名1}<u>{名1}</u>{/each}
