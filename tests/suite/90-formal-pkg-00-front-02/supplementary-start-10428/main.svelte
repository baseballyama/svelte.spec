<script>
	let xs = ['a', 'b'];
</script>

{#snippet 𐐨()}<b>s</b>{/snippet}{@render 𐐨()}{#each xs as x, 𐐨}<i>{x + 𐐨}</i>{/each}{#each xs as 𐐨}<u>{𐐨}</u>{/each}
{#snippet 𐐨a()}<b>s</b>{/snippet}{@render 𐐨a()}{#each xs as x, 𐐨a}<i>{x + 𐐨a}</i>{/each}{#each xs as 𐐨a}<u>{𐐨a}</u>{/each}
