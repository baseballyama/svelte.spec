<script>import C from './C.svelte'; export let x;</script>
<svelte:component this={C}><svelte:fragment slot="a">a</svelte:fragment></svelte:component>
{#if x}<svelte:self x={false} />{/if}
