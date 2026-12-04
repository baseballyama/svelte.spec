<script>
	import { getAllContexts, onDestroy } from 'svelte';
	import C7 from './C7.svelte';
	console.log('keys 0.0.1.0 0 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0.0.1.0 1 ' + (document.getElementById('m0.0.1.0') !== null)));
</script>

<i id="m0.0.1.0"></i>
<C7 />
