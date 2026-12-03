<script>
	import { getAllContexts, onDestroy, setContext } from 'svelte';
	import C5 from './C5.svelte';
	setContext('a', 5);
	onDestroy(() => console.log('teardown 0.0.1 1 ' + (document.getElementById('m0.0.1') !== null)));
	console.log('keys 0.0.1 2 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.0.1"></i>
<C5 />
