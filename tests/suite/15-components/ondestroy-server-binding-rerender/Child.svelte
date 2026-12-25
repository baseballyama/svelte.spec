<script>
	import { onDestroy } from 'svelte';
	let { value = $bindable() } = $props();
	value = 'set';
	console.log('create');
	onDestroy(() => console.log('destroy'));
</script>
