<script>
	let { v, n } = $props();
</script>

<p class="a b">1</p>
<p class={v}>2</p>
<p class="{v}">3</p>
<p class="a {v} b{n}">4</p>
<p class={'x' + n}>5</p>
<svg class={v}><g class="s"/><g class="s{n}"/></svg>
<math class="{v}"><mi class={v}>6</mi></math>
<p {...{ class: v }}>7</p>
