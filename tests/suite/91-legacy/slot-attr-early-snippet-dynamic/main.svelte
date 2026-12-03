<script>
	let x = 'a';
</script>

{#snippet s()}<p slot={x}>a</p>{/snippet}
{@render s()}
