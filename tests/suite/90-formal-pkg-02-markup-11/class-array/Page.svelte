<script>
	let { v, a } = $props();
</script>

<p class={v}>1</p>
<p class={['s', v, a && 't', { u: a, w: 1 }]}>2</p>
<p {...{ class: v }}>3</p>
