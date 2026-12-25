<script>
	let xs = ['a', 'b'];
</script>

{#snippet a𝑥()}<b>s</b>{/snippet}{@render a𝑥()}{#each xs as x, a𝑥}<i>{x + a𝑥}</i>{/each}{#each xs as a𝑥}<u>{a𝑥}</u>{/each}
{#snippet a𝑥b()}<b>s</b>{/snippet}{@render a𝑥b()}{#each xs as x, a𝑥b}<i>{x + a𝑥b}</i>{/each}{#each xs as a𝑥b}<u>{a𝑥b}</u>{/each}
