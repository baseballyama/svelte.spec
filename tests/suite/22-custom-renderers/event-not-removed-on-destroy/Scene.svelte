<svelte:options customRenderer="./renderer.js" />
<script>let show = $state(true); export function hide() { show = false; }</script>
{#if show}<box onclick={() => {}} {...{ onother: () => {} }}></box>{/if}
