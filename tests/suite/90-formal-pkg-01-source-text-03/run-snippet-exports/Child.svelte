<script module>
	const m = 'm';
	export const v = 1;
	export { a, b as c, v as w };
	export * as ns from './other.js';
</script>

{#snippet a(p)}<i>{p}{m}</i>{/snippet}
{#snippet b(p)}{@render a(p + p)}{/snippet}
<p>child</p>
