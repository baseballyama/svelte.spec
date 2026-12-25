<script>
	let { onincrement, onclick } = $props();
</script>

<button onclick={() => onincrement?.(1)}>+</button>
<i>{typeof onclick}</i>
