<svelte:options customElement={{}} />
<slot />
{#if 1}<div><slot name="a">b</slot></div>{:else}<slot name="c" />{/if}
{#snippet s()}<slot name="d" />{/snippet}
