<script>
	let xs = ['a', 'b'];
</script>

{#snippet from()}<b>s</b>{/snippet}{@render from()}{#each xs as x, from}<i>{x + from}</i>{/each}{#each xs as from}<u>{from}</u>{/each}{#each xs as from}<p {from}></p>{/each}
