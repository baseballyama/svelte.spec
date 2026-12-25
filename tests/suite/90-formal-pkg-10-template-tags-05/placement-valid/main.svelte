{const x = 1}{x}
<p>{const x = 1}{x}</p>
<C>{const x = 1}{x}</C>
<svelte:element this={'p'}>{const x = 1}{x}</svelte:element>
<svelte:boundary>{const x = 1}{x}</svelte:boundary>
<svelte:head>{const x = 1}{x}<meta /></svelte:head>
<div><C><section>{const x = 1}{x}</section></C></div>
{#if 1}{const x = 1}{x}{:else if 2}{const x = 1}{x}{:else}{const x = 1}{x}{/if}
<svelte:component this={c}>{const x = 1}{x}</svelte:component>
{#if 1}<svelte:self>{const x = 1}{x}</svelte:self>{/if}
{#each [1] as i}{const x = 1}{x}{:else}{const x = 1}{x}{/each}
{#await 1}{const x = 1}{x}{:then v}{const x = 1}{x}{:catch e}{const x = 1}{x}{/await}
{#key 1}{const x = 1}{x}{/key}
{#snippet q()}{const x = 1}{x}{/snippet}
