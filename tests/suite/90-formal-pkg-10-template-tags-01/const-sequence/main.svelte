<script>
	let a = 'A';
	let b = 'B';
	let o = { p: 'P', q: ['Q', 'R'] };
	let yes = true;
</script>

{#if yes}{@const c = (a, b)}<p>{c}</p>{/if}
