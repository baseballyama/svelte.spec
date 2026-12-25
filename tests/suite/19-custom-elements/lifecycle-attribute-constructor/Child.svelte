<svelte:options customElement="ce-t-attr-constructor" />

<script>
	let { n, ...rest } = $props();
</script>

{Object.keys(rest).join(',')}
