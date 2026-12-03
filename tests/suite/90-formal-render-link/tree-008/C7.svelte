<script>
	import { getContext, onDestroy, onMount, setContext } from 'svelte';
	import C8 from './C8.svelte';
	setContext('a', 8);
	console.log('got 0.1.0 1 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 0.1.0 2');
		return () => console.log('teardown 0.1.0 2 ' + (document.getElementById('m0.1.0') !== null));
	});
	onMount(() => {
		console.log('run 0.1.0 3');
		return () => console.log('teardown 0.1.0 3 ' + (document.getElementById('m0.1.0') !== null));
	});
	setContext('a', 2);
	onDestroy(() => console.log('teardown 0.1.0 5 ' + (document.getElementById('m0.1.0') !== null)));
</script>

<i id="m0.1.0"></i>
<C8 />
