<script>
	let { row, children } = $props();
</script>

<ul class="list">{@render row?.()}</ul><div class="rest">{@render children?.()}</div>
