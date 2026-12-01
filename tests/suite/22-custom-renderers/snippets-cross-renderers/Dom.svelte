<svelte:options customRenderer={null} />
<script>let { own } = $props();</script>
<p>{@render own()}</p>
