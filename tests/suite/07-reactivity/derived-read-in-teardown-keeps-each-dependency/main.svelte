<script>
	let hidden = $state(false);
	let count = $state(3);
	const list = $derived(hidden ? [2, 3] : [1, 2, 3]);
	const shown = $derived(list.slice(-count));

	$effect(() => {
		count = list.length;
	});
</script>

<button onclick={() => (hidden = !hidden)}>toggle</button>
<output>{#each shown as item (item)}<span {@attach () => () => list}>{item}</span>{/each}</output>
