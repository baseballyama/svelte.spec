<script>
	import { getAllContexts, getContext, onDestroy, onMount, setContext } from 'svelte';
	import C2 from './C2.svelte';
	console.log('got 0.0 0 ' + String(getContext('c')));
	setContext('c', 8);
	console.log('init 0.0 2');
	onMount(() => {
		console.log('run 0.0 3');
	});
	console.log('keys 0.0 4 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0.0 5 ' + (document.getElementById('m0.0') !== null)));
</script>

<i id="m0.0"></i>
<C2 />
