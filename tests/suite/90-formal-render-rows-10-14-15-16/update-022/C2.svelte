<script>
	import { getContext, onDestroy, onMount, setContext } from 'svelte';
	import C3 from './C3.svelte';
	onMount(() => {
		console.log('run 0.0.0 0');
		return () => console.log('teardown 0.0.0 0 ' + (document.getElementById('m0.0.0') !== null));
	});
	onDestroy(() => console.log('teardown 0.0.0 1 ' + (document.getElementById('m0.0.0') !== null)));
	console.log('init 0.0.0 2');
	console.log('got 0.0.0 3 ' + String(getContext('c')));
	setContext('c', 6);
</script>

<i id="m0.0.0"></i>
<C3 />
