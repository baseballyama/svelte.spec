<svelte:options runes={false} />

<script>
	export let list;
	export let item;
</script>

<p>{list[0].v}</p>
{#await item then resolved}<p>{resolved.v}</p>{/await}
{#if item}{@const same = item}<p>{same.v}</p>{/if}
<slot {item} />
