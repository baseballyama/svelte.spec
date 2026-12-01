<svelte:options customRenderer={null} />
<script>let { msg = 'd' } = $props(); let n = $state(0);</script>
<button onclick={() => n++}>{msg} {n}</button>
