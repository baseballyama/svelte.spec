<script>
	let a = 'A';
	let b = 'B';
	let o = { p: 'P', q: ['Q', 'R'] };
	let yes = true;
</script>

{#if yes}{@const [c, , d = b] = [a]}<p>{c}{d}</p>{/if}
