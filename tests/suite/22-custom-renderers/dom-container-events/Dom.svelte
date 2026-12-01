<svelte:options customRenderer={null} />
<script>let n = $state(0);</script>
<button onclick={() => n++}>{n}</button>
<span onmouseenter={() => n += 10}></span>
