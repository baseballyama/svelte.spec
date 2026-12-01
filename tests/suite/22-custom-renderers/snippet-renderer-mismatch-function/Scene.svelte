<svelte:options customRenderer="./renderer.js" />
<script>let { snippet, missing } = $props();</script>
<box>{@render missing?.()}{@render snippet()}</box>
