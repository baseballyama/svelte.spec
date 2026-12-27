<script>
	let { on, v, w } = $props();
</script><svg><text><tspan>a</tspan>
	<tspan>b</tspan> {v} {w}  {v}
<a><tspan>c</tspan>
<tspan>d</tspan></a>{#if on}<tspan>e</tspan>  <tspan>f</tspan>{/if}</text> <g><rect></rect> <rect></rect></g></svg>