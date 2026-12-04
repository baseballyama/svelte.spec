<script>
	import { getContext, setContext } from 'svelte';
	import C13 from './C13.svelte';
	$effect(() => {
		console.log('run 2 0');
	});
	console.log('got 2 1 ' + String(getContext('c')));
	setContext('c', 1);
</script>

<i id="m2"></i>
<C13 />
