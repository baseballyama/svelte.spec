<script>
	let { q } = $props();
</script>

<div title="t {await q('t')}" id="fixed">a {await q('x')} b {await q('y')}<b>{await q('z')}</b> end {await q('x')}</div>
