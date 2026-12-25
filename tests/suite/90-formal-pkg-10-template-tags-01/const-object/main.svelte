<script>
	let a = 'A';
	let b = 'B';
	let o = { p: 'P', q: ['Q', 'R'] };
	let yes = true;
</script>

{#if yes}{@const { p, q: [r, ...t] } = o}<p>{p}{r}{t[0]}</p>{/if}
