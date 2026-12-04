<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	import C26 from './C26.svelte';
	$effect(() => {
		console.log('run 2.2.1 0');
		return () => console.log('teardown 2.2.1 0 ' + (document.getElementById('m2.2.1') !== null));
	});
	onMount(() => {
		console.log('run 2.2.1 1');
		return () => console.log('teardown 2.2.1 1 ' + (document.getElementById('m2.2.1') !== null));
	});
	console.log('got 2.2.1 2 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 2.2.1 3 ' + (document.getElementById('m2.2.1') !== null)));
</script>

<i id="m2.2.1"></i>
<C26 />
