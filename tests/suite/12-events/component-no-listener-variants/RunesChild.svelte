<script>
	let { title, ...rest } = $props();
</script>

<button class="runes" title={rest.title ?? title}>{Object.keys(rest).join(',')}</button>
