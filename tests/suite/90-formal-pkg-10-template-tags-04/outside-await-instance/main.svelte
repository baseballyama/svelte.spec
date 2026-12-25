<script module>
	const show = (v) => (typeof v === 'string' ? v : typeof v);
</script>

<script>
	const b = 'outer';
</script>

{#await 1 then x}{#snippet b()}<b>s</b>{/snippet}{x}{@render b()}{show(typeof b === 'undefined' ? undefined : b)}{/await}<i>{show(typeof b === 'undefined' ? undefined : b)}</i>
