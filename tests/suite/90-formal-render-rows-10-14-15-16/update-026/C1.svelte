<script>
	import { getAllContexts, onDestroy, setContext } from 'svelte';
	import C2 from './C2.svelte';
	$effect.pre(() => {
		console.log('init 0 0');
	});
	console.log('keys 0 1 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0 2 ' + (document.getElementById('m0') !== null)));
	setContext('b', 6);
</script>

<i id="m0"></i>
<C2 />
