<svelte:options customRenderer="./renderer.js" />
<script>let show = $state(true); export function toggle() { show = !show; }</script>
{#if show}<box>a</box>{/if}
<box>b</box>
<!-- c -->
