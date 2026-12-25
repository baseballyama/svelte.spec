<script>
	let xs = ['a', 'b'];
</script>

{#snippet undefined()}<b>s</b>{/snippet}{@render undefined()}{#each xs as x, undefined}<i>{x + undefined}</i>{/each}{#each xs as undefined}<u>{undefined}</u>{/each}{#each xs as undefined}<p {undefined}></p>{/each}
