<script>
	let xs = ['a', 'b'];
</script>

{#snippet get()}<b>s</b>{/snippet}{@render get()}{#each xs as x, get}<i>{x + get}</i>{/each}{#each xs as get}<u>{get}</u>{/each}{#each xs as get}<p {get}></p>{/each}
