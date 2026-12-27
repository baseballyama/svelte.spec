<script>
	let { v } = $props();
</script>

<p class={v}></p>
<p class="a{v}"></p>
<p {...{ class: [v, 'b'] }}></p>
<p class={{ '<i class="x">': true, '&amp;': 1 }}></p>
<p style={v}></p>
<p style="--x: {v}"></p>
