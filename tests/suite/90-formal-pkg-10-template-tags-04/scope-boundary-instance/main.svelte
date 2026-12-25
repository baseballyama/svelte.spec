<script module>
	const show = (v) => (typeof v === 'string' ? v : typeof v);
</script>

<script>
	const b = 'outer';
</script>

<svelte:boundary>{let b = 'inner'}<b>{show(typeof b === 'undefined' ? undefined : b)}</b></svelte:boundary><i>{show(typeof b === 'undefined' ? undefined : b)}</i>
