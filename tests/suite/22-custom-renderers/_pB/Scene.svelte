<svelte:options customRenderer="./renderer.js" />
<script>let { msg = 'x' } = $props();</script>
<!-- a comment -->
<box>{msg}</box>
