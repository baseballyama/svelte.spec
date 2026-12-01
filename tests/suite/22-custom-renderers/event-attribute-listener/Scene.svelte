<svelte:options customRenderer="./renderer.js" />
<script>let n = $state(0);</script>
<box onclick={() => n++} onmyevent={() => (n += 10)} onMixedCase={() => (n += 100)}>{n}</box>
