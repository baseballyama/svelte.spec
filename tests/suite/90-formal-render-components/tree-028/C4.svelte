<script>
	import { getAllContexts, onMount } from 'svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	onMount(() => {
		console.log('run 1.1.0 0');
	});
	console.log('keys 1.1.0 1 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 1.1.0 2');
		return () => console.log('teardown 1.1.0 2 ' + (document.getElementById('m1.1.0') !== null));
	});
</script>

<i id="m1.1.0"></i>
<C5 />
<C6 />
