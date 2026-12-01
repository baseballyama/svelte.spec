<script>
	let n = $state(1);
	let summary = $derived.by(() => {
		let total = $state(0);
		total = n * 10;
		const box = $state({ items: [] });
		box.items.push(n);
		box.extra = true;
		delete box.extra;
		return `${total} ${box.items.length} ${Object.keys(box).join(',')}`;
	});
</script>

<button onclick={() => n++}>{summary}</button>
