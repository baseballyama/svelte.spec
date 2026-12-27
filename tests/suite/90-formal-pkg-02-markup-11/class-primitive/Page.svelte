<script>
	let { v } = $props();
</script>

<p class={v}>1</p>
<p class="{v}">2</p>
<p class={0}>3</p>
<p class={false}>4</p>
<svg class={v}></svg>
<p {...{ class: v }}>5</p>
