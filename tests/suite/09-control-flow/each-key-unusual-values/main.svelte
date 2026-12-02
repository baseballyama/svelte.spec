<script>
	const sym = Symbol('s');
	const fn = () => {};
	let keys = $state.raw(['', 'é', '\u{1F600}', sym, fn, null, undefined, 0n, true]);
</script>

<button onclick={() => (keys = keys.slice().reverse())}>reverse</button>
<p>{#each keys as k (k)}<span>{typeof k}</span>{/each}</p>
