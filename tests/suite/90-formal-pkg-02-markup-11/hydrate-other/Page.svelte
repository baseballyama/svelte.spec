<script>
	let { v, w, s, t } = $props();
</script>

<p class={v}>1</p>
<p class="{v}">2</p>
<p class={[v]}>3</p>
<p class={w}>4</p>
<p class={{ a: v, b: w }}>5</p>
<svg class={v}><g class={w}/></svg>
<p style={s}>6</p>
<p style="{s}">7</p>
<p style={t}>8</p>
