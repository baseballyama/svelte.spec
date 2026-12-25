<script>
	import Child from './Child.svelte';
	import { onDestroy } from 'svelte';
	onDestroy(() => console.log('destroy parent'));
	let value = $state('set');
</script>

<Child bind:value />{(() => {
	throw new Error('render');
})()}
