<script module>
	const show = (v) => (typeof v === 'string' ? v : typeof v);
</script>

<script>
	const b = 'outer';
</script>

{#key 1}{#snippet b()}<b>s</b>{/snippet}{@render b()}{show(typeof b === 'undefined' ? undefined : b)}{/key}<i>{show(typeof b === 'undefined' ? undefined : b)}</i>
