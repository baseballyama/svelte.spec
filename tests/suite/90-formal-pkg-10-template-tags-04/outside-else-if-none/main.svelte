<script module>
	const show = (v) => (typeof v === 'string' ? v : typeof v);
</script>

{#if false}x{:else if true}{#snippet b()}<b>s</b>{/snippet}{@render b()}{show(typeof b === 'undefined' ? undefined : b)}{/if}<i>{show(typeof b === 'undefined' ? undefined : b)}</i>
