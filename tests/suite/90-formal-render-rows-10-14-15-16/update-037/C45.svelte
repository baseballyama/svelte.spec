<script>
	import { getAllContexts } from 'svelte';
	import C46 from './C46.svelte';
	console.log('keys 2.2 0 ' + [...getAllContexts().keys()].join(','));
	console.log('init 2.2 1');
	$effect.pre(() => {
		console.log('init 2.2 2');
	});
	$effect.pre(() => {
		console.log('init 2.2 3');
	});
	$effect(() => {
		console.log('run 2.2 4');
		return () => console.log('teardown 2.2 4 ' + (document.getElementById('m2.2') !== null));
	});
</script>

<i id="m2.2"></i>
<C46 />
