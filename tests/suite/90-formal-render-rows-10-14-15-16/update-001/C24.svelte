<script>
	import { getAllContexts, onDestroy } from 'svelte';
	import C25 from './C25.svelte';
	console.log('keys 2.1 0 ' + [...getAllContexts().keys()].join(','));
	onDestroy(() => console.log('teardown 2.1 1 ' + (document.getElementById('m2.1') !== null)));
</script>

<i id="m2.1"></i>
<C25 />
