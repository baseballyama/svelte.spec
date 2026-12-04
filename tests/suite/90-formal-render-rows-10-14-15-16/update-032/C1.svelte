<script>
	import { getContext, onDestroy, onMount, setContext } from 'svelte';
	import C2 from './C2.svelte';
	import C6 from './C6.svelte';
	console.log('got 0.0 0 ' + String(getContext('a')));
	console.log('got 0.0 1 ' + String(getContext('b')));
	setContext('c', 6);
	onMount(() => {
		console.log('run 0.0 3');
		return () => console.log('teardown 0.0 3 ' + (document.getElementById('m0.0') !== null));
	});
	onDestroy(() => console.log('teardown 0.0 4 ' + (document.getElementById('m0.0') !== null)));
</script>

<i id="m0.0"></i>
<C2 />
<C6 />
