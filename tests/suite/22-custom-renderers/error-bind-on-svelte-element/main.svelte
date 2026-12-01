<svelte:options customRenderer="./renderer.js" />
<script>let el = $state(); let tag = $state('box');</script>
<svelte:element this={tag} bind:this={el} />
