<script>
	export let a, b, p, items;
</script>

{#if a}x{:else if b}y{:else}z{/if}
{ #if a}x{ :else if b}y{/if}
{#each items as item, i (item)}{item}{i}{:else}e{/each}
{#each items as { x, y = 1 }}{x}{y}{/each}
{#each items}x{/each}
{#await p}a{:then v}{v}{:catch e}{e}{/await}
{#await p then v}{v}{/await}
{ #await p}a{ :then v}{v}{ :catch e}{e}{/await}
{#key a}x{/key}
{ #key a}x{/key}
