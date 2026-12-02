<script>
	import { tick } from 'svelte';
	let selected = $state(-1);
	let current = $state();
	let div;
</script>

{#each [1, 2, 3] as n, i}
	<button
		onclick={async () => {
			selected = i;
			await tick();
			current = div?.textContent;
		}}>{n}</button
	>
{/each}
{#each [1, 2, 3] as n, i}
	{#if selected === i}
		<div bind:this={div}>{n}</div>
	{/if}
{/each}
<p>{current ?? '...'}</p>
