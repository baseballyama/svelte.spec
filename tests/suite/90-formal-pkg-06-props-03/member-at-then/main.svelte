<script>
	let props = $props();
</script>

{#await 1 then x}{x}{props.$$x}{/await}
