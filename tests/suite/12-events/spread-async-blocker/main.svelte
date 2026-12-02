<script>
	await new Promise((r) => setTimeout(r));
	const rest = { onclick: () => console.log('click'), onping: () => console.log('ping') };
</script>

<button {...rest}>x</button>
<svelte:element this="p" onping={rest.onping}></svelte:element>
