<svelte:options customRenderer="./renderer.js" />
<script>let n = $state(1);</script>
<table>text {n}</table>
<tr>{n}</tr>
