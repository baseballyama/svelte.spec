<script>
	import { getContext, onDestroy, onMount, setContext } from 'svelte';
	import C10 from './C10.svelte';
	console.log('got 1.0.1 0 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 1.0.1 1');
	});
	onDestroy(() => console.log('teardown 1.0.1 2 ' + (document.getElementById('m1.0.1') !== null)));
	onMount(() => {
		console.log('run 1.0.1 3');
	});
	setContext('c', 1);
</script>

<i id="m1.0.1"></i>
<C10 />
