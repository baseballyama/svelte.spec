<script>
	let a = 'A';
	let b = 'B';
	let o = { p: 'P', q: ['Q', 'R'] };
	let yes = true;
</script>

{#snippet s(x, y)}<i>{x}{y}</i>{/snippet}{@render
 s(a, b) }
