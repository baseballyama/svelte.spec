<script>
	import { readable } from 'svelte/store';

	const h = readable('H');
</script>

{#snippet s(y = $h)}<p>{y}</p>{/snippet}
{@render s()}
{@render s('a')}
