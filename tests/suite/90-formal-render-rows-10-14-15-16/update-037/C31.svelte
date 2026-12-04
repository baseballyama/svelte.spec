<script>
	import { getAllContexts, onMount, setContext } from 'svelte';
	import C32 from './C32.svelte';
	import C33 from './C33.svelte';
	setContext('b', 7);
	console.log('keys 1.2.1.1 1 ' + [...getAllContexts().keys()].join(','));
	console.log('init 1.2.1.1 2');
	onMount(() => {
		console.log('run 1.2.1.1 3');
	});
	onMount(() => {
		console.log('run 1.2.1.1 4');
	});
</script>

<i id="m1.2.1.1"></i>
<C32 />
<C33 />
