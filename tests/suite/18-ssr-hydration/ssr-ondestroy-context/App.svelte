<script>
	import { getContext, onDestroy } from 'svelte';
	let { fail = false } = $props();
	onDestroy(() => {
		try {
			console.log('got ' + getContext('k'));
		} catch (e) {
			console.log('threw');
		}
	});
</script>

{getContext('k')}{#if fail}{(() => {
	throw new Error('render');
})()}{/if}
