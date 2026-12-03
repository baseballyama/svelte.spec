<script>
	import { getAllContexts, onMount } from 'svelte';
	import C38 from './C38.svelte';
	console.log('keys 2.1.0.1 0 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 2.1.0.1 1');
		return () => console.log('teardown 2.1.0.1 1 ' + (document.getElementById('m2.1.0.1') !== null));
	});
</script>

<i id="m2.1.0.1"></i>
<C38 />
