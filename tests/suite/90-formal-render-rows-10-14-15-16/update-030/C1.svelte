<script>
	import { getAllContexts, onMount, setContext } from 'svelte';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	console.log('init 0.0 0');
	$effect.pre(() => {
		console.log('init 0.0 1');
	});
	console.log('keys 0.0 2 ' + [...getAllContexts().keys()].join(','));
	console.log('keys 0.0 3 ' + [...getAllContexts().keys()].join(','));
	setContext('c', 6);
	onMount(() => {
		console.log('run 0.0 5');
		return () => console.log('teardown 0.0 5 ' + (document.getElementById('m0.0') !== null));
	});
</script>

<i id="m0.0"></i>
<C2 />
<C4 />
