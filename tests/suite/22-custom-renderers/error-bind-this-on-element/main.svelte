<svelte:options customRenderer="./renderer.js" />
<script>let el = $state();</script>
<box bind:this={el}></box>
