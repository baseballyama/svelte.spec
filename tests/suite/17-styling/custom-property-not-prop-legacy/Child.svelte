<script>
	export let title;
</script>

<p>{title}|{Object.keys($$props).join(',')}|{Object.keys($$restProps).join(',')}</p>
