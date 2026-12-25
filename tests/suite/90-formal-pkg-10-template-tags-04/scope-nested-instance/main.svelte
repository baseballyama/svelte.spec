<script module>
	const show = (v) => (typeof v === 'string' ? v : typeof v);
</script>

<script>
	const b = 'outer';
</script>

<section><div>{const { x: [b] } = { x: ['inner'] }}{show(typeof b === 'undefined' ? undefined : b)}</div><p>{show(typeof b === 'undefined' ? undefined : b)}</p></section>
