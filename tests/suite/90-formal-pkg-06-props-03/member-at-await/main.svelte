<script>
	let props = $props();
</script>

{#await props.$$x}a{:then x}{x}{/await}
