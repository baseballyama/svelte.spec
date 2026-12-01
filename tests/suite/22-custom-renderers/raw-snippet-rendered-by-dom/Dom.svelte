<svelte:options customRenderer={null} />
<script>let { snippet } = $props();</script>
<p>{@render snippet()}</p>
