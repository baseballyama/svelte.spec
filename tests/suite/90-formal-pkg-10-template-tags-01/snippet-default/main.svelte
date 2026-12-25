<script>
	let a = 'A';
	let b = 'B';
	let o = { p: 'P', q: ['Q', 'R'] };
	let yes = true;
</script>

{#snippet f(x, y = 'd')}<b>{x}{y}</b>{/snippet}{@render f(a)}
