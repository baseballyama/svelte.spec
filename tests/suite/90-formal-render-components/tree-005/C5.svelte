<script>
	import { getContext, onDestroy, onMount, setContext } from 'svelte';
	import C6 from './C6.svelte';
	onMount(() => {
		console.log('run 1.0 0');
	});
	console.log('got 1.0 1 ' + String(getContext('c')));
	setContext('b', 7);
	onDestroy(() => console.log('teardown 1.0 3 ' + (document.getElementById('m1.0') !== null)));
</script>

<i id="m1.0"></i>
<C6 />
