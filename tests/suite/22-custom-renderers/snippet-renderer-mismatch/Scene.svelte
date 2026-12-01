<svelte:options customRenderer="./renderer.js" />
<script>let { snippet } = $props();</script>
<box>{@render snippet()}</box>
