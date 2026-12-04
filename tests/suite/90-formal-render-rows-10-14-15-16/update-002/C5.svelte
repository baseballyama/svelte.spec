<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	import C6 from './C6.svelte';
	import C10 from './C10.svelte';
	$effect(() => {
		console.log('run 1.2 0');
		return () => console.log('teardown 1.2 0 ' + (document.getElementById('m1.2') !== null));
	});
	console.log('got 1.2 1 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 1.2 2');
	});
	console.log('got 1.2 3 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown 1.2 4 ' + (document.getElementById('m1.2') !== null)));
</script>

<i id="m1.2"></i>
<C6 />
<C10 />
