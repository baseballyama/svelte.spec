<script>
	let { v, a, b } = $props();
</script>

<p class={v}>1</p>
<p class={{ z: a, 'b  c': b, a: !b }}>2</p>
<svg class={v}></svg>
<p {...{ class: v }}>3</p>
