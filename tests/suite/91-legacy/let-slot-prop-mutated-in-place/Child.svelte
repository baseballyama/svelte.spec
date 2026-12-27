<svelte:options runes={false} />
<script>
	let o = { a: 1 };
</script>

<slot {o} />
<slot name="named" {o} />
<button on:click={() => (o.a += 1)}>mutate</button>
