<script>
	let { a = 'a', b = 'b' } = $props();
</script>

<svg><text>{a} {b}</text><text>{a}  {b}</text><text>{a}  <tspan>{b}</tspan></text></svg>
