<script>
	import { hasContext, setContext } from 'svelte';
	import C1 from './C1.svelte';
	setContext('a', 9);
	$effect(() => {
		console.log('run r 1');
	});
	$effect.pre(() => {
		console.log('init r 2');
	});
	console.log('had r 3 ' + hasContext('c'));
</script>

<i id="mr"></i>
<C1 />
