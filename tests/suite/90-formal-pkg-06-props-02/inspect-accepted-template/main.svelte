{#if $inspect(1)}{@const y = $inspect(2)}{@html $inspect(y)}{/if}
{#each [1] as z ($inspect(z))}<p class:a={$inspect(z)} style:color={$inspect(z)} {...{ b: $inspect(z) }}></p>{/each}
{#key $inspect(1)}{#snippet s(q = $inspect(1))}{q}{/snippet}{@render s($inspect(1))}{/key}
