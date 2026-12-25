<script>
	let a = 'A';
	let b = 'B';
	let o = { p: 'P', q: ['Q', 'R'] };
	let yes = true;
</script>

<p title="t">{a}</p>{#each o.q as v}{v}{/each}{#snippet f<T>(x)}{x}{/snippet}
