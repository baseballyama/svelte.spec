<script>
	import C from './C.svelte';
	let { toggle } = $props();
	let on = $state(false);
	toggle(() => (on = !on));
</script>

<section>{#if on}<C />{/if}</section>

<style> section { column-count: 2; } </style>
