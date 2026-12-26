<script>
	let { k, children } = $props();
</script>{@render children(k, { t: 'one' })}|{@render children(k + 1, { t: k }, 'given')}