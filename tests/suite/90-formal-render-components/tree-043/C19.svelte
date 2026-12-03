<script>
	import { getAllContexts, getContext, hasContext, onMount } from 'svelte';
	import C20 from './C20.svelte';
	import C23 from './C23.svelte';
	console.log('had 2 0 ' + hasContext('b'));
	console.log('keys 2 1 ' + [...getAllContexts().keys()].join(','));
	console.log('got 2 2 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 2 3');
	});
</script>

<i id="m2"></i>
<C20 />
<C23 />
