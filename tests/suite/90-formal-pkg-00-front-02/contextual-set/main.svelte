<script>
	let xs = ['a', 'b'];
</script>

{#snippet set()}<b>s</b>{/snippet}{@render set()}{#each xs as x, set}<i>{x + set}</i>{/each}{#each xs as set}<u>{set}</u>{/each}{#each xs as set}<p {set}></p>{/each}
