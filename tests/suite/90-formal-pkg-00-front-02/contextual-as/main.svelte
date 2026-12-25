<script>
	let xs = ['a', 'b'];
</script>

{#snippet as()}<b>s</b>{/snippet}{@render as()}{#each xs as x, as}<i>{x + as}</i>{/each}{#each xs as as}<u>{as}</u>{/each}{#each xs as as}<p {as}></p>{/each}
