<script>
	import { getContext, setContext } from 'svelte';
	import C5 from './C5.svelte';
	$effect(() => {
		console.log('run 0.0.1 0');
	});
	console.log('got 0.0.1 1 ' + String(getContext('a')));
	setContext('b', 1);
</script>

<i id="m0.0.1"></i>
<C5 />
