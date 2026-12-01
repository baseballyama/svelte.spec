<svelte:options customRenderer="./renderer.js" />
<script>let n = $state(1);</script>
<noscript a={n} b="s" onclick={() => {}}><nos>x</nos>{n}</noscript>
<noScript><nos>y</nos></noScript>
