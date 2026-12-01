<svelte:options customElement="cr-scene-a" customRenderer="./renderer.js" />
<script>let { n = 1 } = $props();</script>
<box>{n}</box>

