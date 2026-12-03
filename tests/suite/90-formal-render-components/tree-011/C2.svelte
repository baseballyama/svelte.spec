<script>
	import { getAllContexts, getContext } from 'svelte';
	import C3 from './C3.svelte';
	$effect.pre(() => {
		console.log('init 0.0.0 0');
	});
	console.log('got 0.0.0 1 ' + String(getContext('b')));
	console.log('keys 0.0.0 2 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.0.0"></i>
<C3 />
