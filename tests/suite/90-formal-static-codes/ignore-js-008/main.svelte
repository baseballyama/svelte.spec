<script>
	let { x } = $props();
	const a = 1;
	/* svelte-ignore foo */ const b = 2;
</script>

<p>{a}{b}{x}</p>
