<svelte:options customRenderer="./renderer.js" />
<script>let { n } = $props();</script>
<box>{n}</box>
