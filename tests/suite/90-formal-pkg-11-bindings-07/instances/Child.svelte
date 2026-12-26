<script>
	let { group = $bindable(), first, second } = $props();
</script>

<input type="checkbox" bind:group={group} value={first} />
<input type="checkbox" bind:group={group} value={second} />
{#each ["e"] as x}<input type="checkbox" bind:group={group} value={x} />{/each}
