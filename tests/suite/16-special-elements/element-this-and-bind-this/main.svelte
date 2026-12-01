<script>let el; let tag = 'div';</script>
<svelte:element bind:this={el} this={tag} />
<svelte:element this={tag} bind:this={el} />
