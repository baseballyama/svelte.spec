<svelte:options customElement="ce-f-p1902-static" />
<slot />
{#if 1}<div><slot name="a">b</slot></div>{:else}<slot name="c" />{/if}
