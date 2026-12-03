<svelte:options customRenderer="./renderer.js" />
<script>let { message } = $props();</script>
<b>{message}</b>
