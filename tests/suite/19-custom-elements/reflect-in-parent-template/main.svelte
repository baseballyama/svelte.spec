<script>
	import './Inner.svelte';
	let count = 1;
</script>

<button on:click={() => count++}>inc</button>
<ce-t-reflect-inner value={count}></ce-t-reflect-inner>
{#each [count] as row}
	{row}
{/each}
