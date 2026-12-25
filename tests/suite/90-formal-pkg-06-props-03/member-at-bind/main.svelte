<script>
	let props = $props();
</script>

<input bind:value={() => props.$$x, () => {}} />
