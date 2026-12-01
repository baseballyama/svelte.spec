<script>
	let { n } = $props();
	let d = $derived.by(() => {
		if (n === 1) throw new Error('derived failed');
		return n;
	});
</script>

<button onclick={() => { try { d; } catch {} }}>read</button>
