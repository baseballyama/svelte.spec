<script>
	import { getAllContexts, onDestroy, setContext } from 'svelte';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	console.log('init 1.0.0.1 0');
	console.log('keys 1.0.0.1 1 ' + [...getAllContexts().keys()].join(','));
	console.log('init 1.0.0.1 2');
	setContext('c', 6);
	onDestroy(() => console.log('teardown 1.0.0.1 4 ' + (document.getElementById('m1.0.0.1') !== null)));
</script>

<i id="m1.0.0.1"></i>
<C14 />
<C15 />
