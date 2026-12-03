<svelte:options customRenderer="./renderer.js" />
<script>let { n } = $props();</script>
<inner {n}></inner>
