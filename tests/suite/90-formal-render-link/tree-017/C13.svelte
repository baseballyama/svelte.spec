<script>
	import { getContext, onDestroy, onMount, setContext } from 'svelte';
	import C14 from './C14.svelte';
	setContext('b', 8);
	console.log('got 0.2 1 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 0.2 2');
	});
	onDestroy(() => console.log('teardown 0.2 3 ' + (document.getElementById('m0.2') !== null)));
	onMount(() => {
		console.log('run 0.2 4');
		return () => console.log('teardown 0.2 4 ' + (document.getElementById('m0.2') !== null));
	});
</script>

<i id="m0.2"></i>
<C14 />
