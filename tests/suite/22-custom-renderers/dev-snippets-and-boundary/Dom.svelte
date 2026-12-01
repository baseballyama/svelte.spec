<svelte:options customRenderer={null} />
<script>let { item, children } = $props();</script>
<p>{@render item('a', 1)}{@render children()}</p>
