<svelte:options customRenderer="./renderer.js" />
<script>let x = $state(true);</script>
<p>{#if x}<div></div>{/if}</p>
