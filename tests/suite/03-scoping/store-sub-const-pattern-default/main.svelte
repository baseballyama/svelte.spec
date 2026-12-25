<script>
	import { readable } from 'svelte/store';

	const h = readable('H');
</script>

{#if true}{@const { y = $h } = {}}<p>{y}</p>{/if}
