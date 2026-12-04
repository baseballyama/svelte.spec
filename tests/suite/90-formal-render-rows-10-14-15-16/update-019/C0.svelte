<script>
	import { getAllContexts, onMount } from 'svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	onMount(() => {
		console.log('run r 0');
	});
	console.log('keys r 1 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="mr"></i>
<C1 />
<C2 />
