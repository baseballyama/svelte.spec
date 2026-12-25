<script module>
	const show = (v) => (typeof v === 'string' ? v : typeof v);
</script>

<script>
	const b = 'outer';
</script>

<svelte:element this={'div'}>{const b = $state('inner')}{show(typeof b === 'undefined' ? undefined : b)}</svelte:element><i>{show(typeof b === 'undefined' ? undefined : b)}</i>
