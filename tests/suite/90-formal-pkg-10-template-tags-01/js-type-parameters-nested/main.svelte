<script>
	let a = 'A';
	let b = 'B';
	let o = { p: 'P', q: ['Q', 'R'] };
	let yes = true;
</script>

{#if yes}<p>{#snippet f<T>(x)}{x}{/snippet}</p>{/if}
