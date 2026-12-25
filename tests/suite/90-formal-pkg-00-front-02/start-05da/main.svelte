<script>
	let xs = ['a', 'b'];
</script>

{#snippet ך()}<b>s</b>{/snippet}{@render ך()}{#each xs as x, ך}<i>{x + ך}</i>{/each}{#each xs as ך}<u>{ך}</u>{/each}
{#snippet ך1()}<b>s</b>{/snippet}{@render ך1()}{#each xs as x, ך1}<i>{x + ך1}</i>{/each}{#each xs as ך1}<u>{ך1}</u>{/each}
