<script>
	import { getAllContexts, getContext } from 'svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	$effect(() => {
		console.log('run 0 0');
		return () => console.log('teardown 0 0 ' + (document.getElementById('m0') !== null));
	});
	console.log('got 0 1 ' + String(getContext('a')));
	console.log('keys 0 2 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0"></i>
<C2 />
<C3 />
