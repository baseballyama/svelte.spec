<script module>
	export { s } from './other.js';
</script>

<script>
	const x = 1;
</script>

{#snippet s()}{x}{/snippet}
{@render s()}
