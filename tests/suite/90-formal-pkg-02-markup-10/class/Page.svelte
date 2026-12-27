<script>
	let { v } = $props();
</script>

<p {...{ class: v }}></p>
<svg class="s" {...{ class: v }}></svg>
<p {...{ class: 'x' }} class={v}></p>
