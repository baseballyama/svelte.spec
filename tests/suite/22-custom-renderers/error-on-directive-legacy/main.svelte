<svelte:options customRenderer="./renderer.js" />
<script>let n = 0;</script>
<button on:click={() => n++}>{n}</button>
