<script>
	import { readable } from 'svelte/store';

	const h = readable('H');
</script>

{#each [{}, { y: 'a' }] as { y = $h }}<p>{y}</p>{/each}
