<script module>
	const show = (v) => (typeof v === 'string' ? v : typeof v);
</script>

<script>
	const b = 'outer';
</script>

<svelte:boundary>{#snippet b()}<b>s</b>{/snippet}{@render b()}{show(typeof b === 'undefined' ? undefined : b)}</svelte:boundary><i>{show(typeof b === 'undefined' ? undefined : b)}</i>
