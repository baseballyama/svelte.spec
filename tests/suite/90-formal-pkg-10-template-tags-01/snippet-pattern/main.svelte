<script>
	let a = 'A';
	let b = 'B';
	let o = { p: 'P', q: ['Q', 'R'] };
	let yes = true;
</script>

{#snippet f({ p, q: [r] }, [x = 'd'])}<b>{p}{r}{x}</b>{/snippet}{@render f(o, [])}
