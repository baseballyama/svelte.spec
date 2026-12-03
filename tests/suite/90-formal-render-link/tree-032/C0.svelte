<script>
	import { getAllContexts, getContext, onDestroy, onMount } from 'svelte';
	import C1 from './C1.svelte';
	console.log('got r 0 ' + String(getContext('c')));
	onMount(() => {
		console.log('run r 1');
		return () => console.log('teardown r 1 ' + (document.getElementById('mr') !== null));
	});
	onDestroy(() => console.log('teardown r 2 ' + (document.getElementById('mr') !== null)));
	console.log('keys r 3 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="mr"></i>
<C1 />
