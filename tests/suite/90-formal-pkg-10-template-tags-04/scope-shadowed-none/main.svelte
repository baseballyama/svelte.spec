<script module>
	const show = (v) => (typeof v === 'string' ? v : typeof v);
</script>

<div>{let b = 'inner'}<p>{let b = 'innermost'}{show(typeof b === 'undefined' ? undefined : b)}</p>{show(typeof b === 'undefined' ? undefined : b)}</div>{show(typeof b === 'undefined' ? undefined : b)}
