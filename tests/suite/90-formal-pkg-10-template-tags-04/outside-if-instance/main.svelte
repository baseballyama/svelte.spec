<script module>
	const show = (v) => (typeof v === 'string' ? v : typeof v);
</script>

<script>
	const b = 'outer';
</script>

{#if true}{#snippet b()}<b>s</b>{/snippet}{@render b()}{#if true}{show(typeof b === 'undefined' ? undefined : b)}{/if}{/if}{#if false}x{:else}<i>{show(typeof b === 'undefined' ? undefined : b)}</i>{/if}
