<script module>
	const show = (v) => (typeof v === 'string' ? v : typeof v);
</script>

<script>
	const b = 'outer';
</script>

<div>{#snippet b()}<b>s</b>{/snippet}{@render b()}{show(typeof b === 'undefined' ? undefined : b)}</div><i>{show(typeof b === 'undefined' ? undefined : b)}</i>
