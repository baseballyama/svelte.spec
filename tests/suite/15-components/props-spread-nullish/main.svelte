<script>
	import Show from './Show.svelte';
	const nothing = null;
	const missing = undefined;
</script>

<Show a="1" {...nothing} {...missing} b="2" />
