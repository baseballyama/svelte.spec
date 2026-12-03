<script>
	import { getContext, hasContext, onDestroy, onMount } from 'svelte';
	import C14 from './C14.svelte';
	console.log('got 1.0.1.1 0 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 1.0.1.1 1');
		return () => console.log('teardown 1.0.1.1 1 ' + (document.getElementById('m1.0.1.1') !== null));
	});
	$effect(() => {
		console.log('run 1.0.1.1 2');
	});
	console.log('had 1.0.1.1 3 ' + hasContext('a'));
	console.log('got 1.0.1.1 4 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 1.0.1.1 5 ' + (document.getElementById('m1.0.1.1') !== null)));
</script>

<i id="m1.0.1.1"></i>
<C14 />
