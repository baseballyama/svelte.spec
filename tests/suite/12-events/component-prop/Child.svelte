<script>
	let { onlabel, ...rest } = $props();
</script>

<button>{onlabel} {typeof rest.onclick}</button>
