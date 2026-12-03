<script>
	import { getAllContexts, onDestroy, onMount, setContext } from 'svelte';
	import C27 from './C27.svelte';
	onMount(() => {
		console.log('run 1.0.1.1 0');
		return () => console.log('teardown 1.0.1.1 0 ' + (document.getElementById('m1.0.1.1') !== null));
	});
	console.log('keys 1.0.1.1 1 ' + [...getAllContexts().keys()].join(','));
	setContext('a', 9);
	onMount(() => {
		console.log('run 1.0.1.1 3');
		return () => console.log('teardown 1.0.1.1 3 ' + (document.getElementById('m1.0.1.1') !== null));
	});
	onDestroy(() => console.log('teardown 1.0.1.1 4 ' + (document.getElementById('m1.0.1.1') !== null)));
</script>

<i id="m1.0.1.1"></i>
<C27 />
