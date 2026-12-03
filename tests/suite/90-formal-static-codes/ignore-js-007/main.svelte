<script>
	let { x } = $props();
	let a = 1, /* svelte-ignore foo */ b = 2;
</script>

<p>{a}{b}{x}</p>
