<script>
	let x = 0, y;
	$: y = x;
</script>

{#snippet s(a)}{a}{/snippet}
{@render s(await x)}
