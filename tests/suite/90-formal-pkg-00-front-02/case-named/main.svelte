<script>
	let xs = ['a', 'b'];
</script>

{#snippet If()}<b>s</b>{/snippet}{@render If()}{#each xs as x, If}<i>{x + If}</i>{/each}{#each xs as If}<u>{If}</u>{/each}
{#snippet NULL()}<b>s</b>{/snippet}{@render NULL()}{#each xs as x, NULL}<i>{x + NULL}</i>{/each}{#each xs as NULL}<u>{NULL}</u>{/each}
{#snippet True()}<b>s</b>{/snippet}{@render True()}{#each xs as x, True}<i>{x + True}</i>{/each}{#each xs as True}<u>{True}</u>{/each}
