<script>
	import { getAllContexts, getContext, onDestroy, setContext } from 'svelte';
	import C7 from './C7.svelte';
	console.log('got 1 0 ' + String(getContext('c')));
	setContext('a', 4);
	console.log('keys 1 2 ' + [...getAllContexts().keys()].join(','));
	$effect.pre(() => {
		console.log('init 1 3');
	});
	onDestroy(() => console.log('teardown 1 4 ' + (document.getElementById('m1') !== null)));
</script>

<i id="m1"></i>
<C7 />
