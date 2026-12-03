<script>
	import { getAllContexts, onDestroy, onMount, setContext } from 'svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	$effect.pre(() => {
		console.log('init 0.1 0');
	});
	onDestroy(() => console.log('teardown 0.1 1 ' + (document.getElementById('m0.1') !== null)));
	onMount(() => {
		console.log('run 0.1 2');
		return () => console.log('teardown 0.1 2 ' + (document.getElementById('m0.1') !== null));
	});
	setContext('c', 2);
	console.log('keys 0.1 4 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.1"></i>
<C7 />
<C8 />
