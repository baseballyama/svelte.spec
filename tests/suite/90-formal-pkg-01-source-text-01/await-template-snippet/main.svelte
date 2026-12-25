<script>
	let x = 0, y;
	$: y = x;
</script>

{#snippet s()}{await x}{/snippet}
{@render s()}
