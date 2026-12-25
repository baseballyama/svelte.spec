<script>
	let x = $state(1), v = $state(1), w = $state(2);
	let list = $state([{ a: 1, b: [1, 2, 3] }]);
	let p = Promise.resolve(1);
</script>

{#if v} {:else if w}
{:else}	{/if}
{#each list as item} {:else}﻿{/each}
{#key v} 
 {/key}
{#await p} {:then} {:catch} {/await}
{#snippet s()} {/snippet}
