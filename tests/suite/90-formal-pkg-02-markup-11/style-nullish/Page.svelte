<script>
	let { v } = $props();
</script>

<p style={v}>1</p>
<p style="{v}">2</p>
<p {...{ style: v }}>3</p>
<svg style={v}></svg>
