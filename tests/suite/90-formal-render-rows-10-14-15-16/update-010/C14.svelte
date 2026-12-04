<script>
	import { getAllContexts, onMount, setContext } from 'svelte';
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	console.log('keys 1.1 0 ' + [...getAllContexts().keys()].join(','));
	console.log('keys 1.1 1 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run 1.1 2');
	});
	setContext('c', 3);
</script>

<i id="m1.1"></i>
<C15 />
<C16 />
