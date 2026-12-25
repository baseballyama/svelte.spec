<script module>
	const show = (v) => (typeof v === 'string' ? v : typeof v);
</script>

<script>
	const b = 'outer';
</script>

{#each [] as x}{show(typeof b === 'undefined' ? undefined : b)}{:else}{#snippet b()}<b>s</b>{/snippet}{@render b()}{show(typeof b === 'undefined' ? undefined : b)}{/each}<i>{show(typeof b === 'undefined' ? undefined : b)}</i>
