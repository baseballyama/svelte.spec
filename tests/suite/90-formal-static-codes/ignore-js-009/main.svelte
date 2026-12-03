<script>
	let { x } = $props();
	const a = 1; // svelte-ignore bidirectional_control_characters
	const b = 'a‮b';
</script>

<p>{a}{b}{x}</p>
