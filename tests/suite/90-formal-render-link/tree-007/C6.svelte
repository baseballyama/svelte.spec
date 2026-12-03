<script>
	import { getAllContexts, hasContext, onMount, setContext } from 'svelte';
	import C7 from './C7.svelte';
	console.log('keys 2.0.2 0 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 2.0.2 1');
	});
	setContext('c', 9);
	console.log('had 2.0.2 3 ' + hasContext('b'));
	$effect(() => {
		console.log('run 2.0.2 4');
	});
	onMount(() => {
		console.log('run 2.0.2 5');
		return () => console.log('teardown 2.0.2 5 ' + (document.getElementById('m2.0.2') !== null));
	});
</script>

<i id="m2.0.2"></i>
<C7 />
