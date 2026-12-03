<script>
	import { getAllContexts } from 'svelte';
	import C8 from './C8.svelte';
	console.log('init 0.1.1.0 0');
	console.log('keys 0.1.1.0 1 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 0.1.1.0 2');
		return () => console.log('teardown 0.1.1.0 2 ' + (document.getElementById('m0.1.1.0') !== null));
	});
	$effect.pre(() => {
		console.log('init 0.1.1.0 3');
	});
	$effect(() => {
		console.log('run 0.1.1.0 4');
		return () => console.log('teardown 0.1.1.0 4 ' + (document.getElementById('m0.1.1.0') !== null));
	});
</script>

<i id="m0.1.1.0"></i>
<C8 />
