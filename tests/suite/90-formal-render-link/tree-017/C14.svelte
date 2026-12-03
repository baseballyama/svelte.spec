<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	console.log('got 0.2.0 0 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 0.2.0 1');
		return () => console.log('teardown 0.2.0 1 ' + (document.getElementById('m0.2.0') !== null));
	});
	setContext('a', 3);
	setContext('c', 2);
	console.log('keys 0.2.0 4 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.2.0"></i>
<C15 />
<C16 />
