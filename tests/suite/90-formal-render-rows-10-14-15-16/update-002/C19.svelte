<script>
	import { getAllContexts, getContext, onMount, setContext } from 'svelte';
	import C20 from './C20.svelte';
	import C21 from './C21.svelte';
	setContext('a', 7);
	console.log('keys 2.0.1.0 1 ' + [...getAllContexts().keys()].join(','));
	console.log('got 2.0.1.0 2 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 2.0.1.0 3');
		return () => console.log('teardown 2.0.1.0 3 ' + (document.getElementById('m2.0.1.0') !== null));
	});
</script>

<i id="m2.0.1.0"></i>
<C20 />
<C21 />
