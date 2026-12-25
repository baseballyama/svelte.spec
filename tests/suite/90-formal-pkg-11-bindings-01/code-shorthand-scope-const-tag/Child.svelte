<script>
	let { value = $bindable(), text = $bindable() } = $props();
</script>

<input bind:value={() => text ?? value, (v) => (text === undefined ? (value = v) : (text = v))} />
