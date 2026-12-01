<svelte:options customRenderer="./renderer.js" />
<script>let { n } = $props(); console.log('scene', n);</script>
<box>{n}</box>
