<svelte:options customRenderer="./renderer.js" />
<script>let n = $state(1);</script>
<box castShadow receiveShadow={n} XY="s" data-Mixed={n}></box>
