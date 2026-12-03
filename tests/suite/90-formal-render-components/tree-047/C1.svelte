<script>
	import { getAllContexts, onDestroy } from 'svelte';
	import C2 from './C2.svelte';
	onDestroy(() => console.log('teardown 0.0 0 ' + (document.getElementById('m0.0') !== null)));
	console.log('keys 0.0 1 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 0.0 2 ' + (document.getElementById('m0.0') !== null)));
</script>

<i id="m0.0"></i>
<C2 />
