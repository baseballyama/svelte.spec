<script>
	let xs = ['a', 'b'];
</script>

{#snippet a𝟘()}<b>s</b>{/snippet}{@render a𝟘()}{#each xs as x, a𝟘}<i>{x + a𝟘}</i>{/each}{#each xs as a𝟘}<u>{a𝟘}</u>{/each}
{#snippet a𝟘b()}<b>s</b>{/snippet}{@render a𝟘b()}{#each xs as x, a𝟘b}<i>{x + a𝟘b}</i>{/each}{#each xs as a𝟘b}<u>{a𝟘b}</u>{/each}
