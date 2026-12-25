<script module>
	const show = (v) => (typeof v === 'string' ? v : typeof v);
</script>

<script>
	const b = 'outer';
</script>

{#each [1] as x}{#snippet b()}<b>s</b>{/snippet}{x}{@render b()}{show(typeof b === 'undefined' ? undefined : b)}{/each}{#each [] as x}x{:else}<i>{show(typeof b === 'undefined' ? undefined : b)}</i>{/each}<i>{show(typeof b === 'undefined' ? undefined : b)}</i>
