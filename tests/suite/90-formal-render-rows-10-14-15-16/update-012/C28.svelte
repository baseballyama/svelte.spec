<script>
	import { getContext, hasContext, onDestroy, onMount } from 'svelte';
	import C29 from './C29.svelte';
	console.log('had 1.0.1.1 0 ' + hasContext('b'));
	onDestroy(() => console.log('teardown 1.0.1.1 1 ' + (document.getElementById('m1.0.1.1') !== null)));
	console.log('got 1.0.1.1 2 ' + String(getContext('b')));
	console.log('had 1.0.1.1 3 ' + hasContext('a'));
	onMount(() => {
		console.log('run 1.0.1.1 4');
	});
	$effect(() => {
		console.log('run 1.0.1.1 5');
		return () => console.log('teardown 1.0.1.1 5 ' + (document.getElementById('m1.0.1.1') !== null));
	});
</script>

<i id="m1.0.1.1"></i>
<C29 />
