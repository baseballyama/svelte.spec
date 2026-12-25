<script module>
	const show = (v) => (typeof v === 'string' ? v : typeof v);
</script>

<script>
	const b = 'outer';
</script>

<div title={show(typeof b === 'undefined' ? undefined : b)}>{const b = 'inner'}{show(typeof b === 'undefined' ? undefined : b)}</div>
