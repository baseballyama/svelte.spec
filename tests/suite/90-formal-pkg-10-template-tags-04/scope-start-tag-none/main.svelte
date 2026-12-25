<script module>
	const show = (v) => (typeof v === 'string' ? v : typeof v);
</script>

<div title={show(typeof b === 'undefined' ? undefined : b)}>{const b = 'inner'}{show(typeof b === 'undefined' ? undefined : b)}</div>
