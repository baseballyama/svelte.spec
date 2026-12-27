{#if 1} {:else if 2}	{:else}
{/if}
{#each [1] as i} {:else} {/each}
{#await 1} {:then} {:catch} {/await}
{#key 1} {/key}{#snippet a()} {/snippet}{#snippet b()}{/snippet}
{#if 1}<!-- a -->{/if}{#if 1}&#32;{/if}{#if 1}a{/if}
<!-- svelte-ignore block_empty -->
{#key 2}{#if 1} {/if}{/key}
<p title="‪a‫‬b">‪a‫</p>
<p>{'‪a‫'}{`‪${''}`}</p>
<!-- svelte-ignore bidirectional_control_characters -->
<p>‪</p>
