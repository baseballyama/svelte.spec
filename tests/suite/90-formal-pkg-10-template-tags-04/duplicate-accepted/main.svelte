{#snippet a()}1{/snippet}{#if true}{#snippet a()}1{/snippet}{:else}{#snippet a()}1{/snippet}{/if}
{#snippet b(a)}{#if a}{#snippet a()}1{/snippet}{/if}{/snippet}
{#snippet c(c)}{c}{/snippet}
