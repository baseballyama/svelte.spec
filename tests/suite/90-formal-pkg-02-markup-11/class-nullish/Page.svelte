<script>
	let { v } = $props();
</script>

<p class={v}>1</p>
<p class="{v}">2</p>
<p class="{v}{v}">3</p>
<p class={[v]}>4</p>
<p class={{ a: v }}>5</p>
<svg class={v}><g class="{v}"/></svg>
<math class={v}></math>
