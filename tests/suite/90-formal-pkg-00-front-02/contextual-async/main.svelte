<script>
	let xs = ['a', 'b'];
</script>

{#snippet async()}<b>s</b>{/snippet}{@render async()}{#each xs as x, async}<i>{x + async}</i>{/each}{#each xs as async}<u>{async}</u>{/each}
