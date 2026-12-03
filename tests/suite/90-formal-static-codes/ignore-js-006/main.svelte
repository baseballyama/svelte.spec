<script>
	let { x } = $props();
	let a = 1; /* svelte-ignore foo */ let b = 2;
</script>

<p>{a}{b}{x}</p>
