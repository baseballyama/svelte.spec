<svelte:options customRenderer={null} />
<script>let el = $state(); let tag = $state('box');</script>
<svelte:element this={tag} bind:this={el} />
