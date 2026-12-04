<script>
	import { getAllContexts, onMount, setContext } from 'svelte';
	import C4 from './C4.svelte';
	onMount(() => {
		console.log('run 0.0.0.1 0');
	});
	setContext('c', 7);
	$effect.pre(() => {
		console.log('init 0.0.0.1 2');
	});
	console.log('keys 0.0.0.1 3 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.0.0.1"></i>
<C4 />
