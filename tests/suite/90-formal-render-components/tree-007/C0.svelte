<script>
	import { getAllContexts, setContext } from 'svelte';
	import C1 from './C1.svelte';
	console.log('keys r 0 ' + [...getAllContexts().keys()].join(','));
	setContext('a', 4);
	setContext('a', 4);
	$effect(() => {
		console.log('run r 3');
	});
	console.log('init r 4');
</script>

<i id="mr"></i>
<C1 />
