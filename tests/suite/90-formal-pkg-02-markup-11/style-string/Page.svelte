<script>
	let { v, n } = $props();
</script>

<p style="color: red; width: 10px">1</p>
<p style={v}>2</p>
<p style="{v}">3</p>
<p style="top: {n}px; {v}">4</p>
<p {...{ style: v }}>5</p>
<svg style={v}></svg>
