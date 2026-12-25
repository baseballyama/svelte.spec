<script module>
	const show = (v) => (typeof v === 'string' ? v : typeof v);
</script>

<script>
	const b = 'outer';
</script>

{#snippet f(p = typeof b)}{#snippet b()}<b>s</b>{/snippet}{p}{@render b()}{show(typeof b === 'undefined' ? undefined : b)}{/snippet}{@render f()}
