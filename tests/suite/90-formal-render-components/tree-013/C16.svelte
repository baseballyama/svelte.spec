<script>
	import { getAllContexts, getContext, onMount } from 'svelte';
	import C17 from './C17.svelte';
	onMount(() => {
		console.log('run 2.1.0.1 0');
	});
	console.log('keys 2.1.0.1 1 ' + [...getAllContexts().keys()].join(','));
	$effect.pre(() => {
		console.log('init 2.1.0.1 2');
	});
	console.log('keys 2.1.0.1 3 ' + [...getAllContexts().keys()].join(','));
	console.log('got 2.1.0.1 4 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 2.1.0.1 5');
		return () => console.log('teardown 2.1.0.1 5 ' + (document.getElementById('m2.1.0.1') !== null));
	});
</script>

<i id="m2.1.0.1"></i>
<C17 />
