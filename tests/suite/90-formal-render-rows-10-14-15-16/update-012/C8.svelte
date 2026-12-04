<script>
	import { getAllContexts, getContext, onDestroy, setContext } from 'svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	console.log('got 0.0.0.1 0 ' + String(getContext('b')));
	console.log('got 0.0.0.1 1 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 0.0.0.1 2 ' + (document.getElementById('m0.0.0.1') !== null)));
	setContext('c', 7);
	console.log('keys 0.0.0.1 4 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0.0.0.1 5 ' + (document.getElementById('m0.0.0.1') !== null)));
</script>

<i id="m0.0.0.1"></i>
<C9 />
<C10 />
