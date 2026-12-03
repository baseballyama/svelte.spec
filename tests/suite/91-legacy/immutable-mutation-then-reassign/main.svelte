<svelte:options immutable />

<script>
	let name = { value: 0 };
</script>

<button on:click={() => name.value++}>{name.value}</button>
<button on:click={() => (name = { value: name.value + 1 })}>{name.value}</button>
