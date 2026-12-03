<script>
	let items = { 0: { clicked: false }, length: 3 };
</script>

<button on:click={() => { items[0].clicked = true; items[2] = { clicked: true }; }}>Show</button>
{#each items as item, i}
	{@const v_item = item}
	<p>{i}{#if v_item?.clicked}<b>v</b>{/if}{#if item?.clicked}<i>i</i>{/if}</p>
{/each}
