<script>
	let { a, b, v } = $props();
</script>

<p title="s" {...a} lang={v} {...b}></p>
<p {...a} title="s"></p>
<p {...{ title: v, 'data-x': v }} data-x="y{v}"></p>
<svg viewBox="0 0 1 1" {...a}></svg>
