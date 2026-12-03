<script>
	let { l } = $props();
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
</script>

<svelte:window onclick={H(l, false)} /><i>{l}</i>
