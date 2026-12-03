<script>
	import { getContext, onDestroy, onMount } from 'svelte';
	import C12 from './C12.svelte';
	onDestroy(() => console.log('teardown 1.0.1.0 0 ' + (document.getElementById('m1.0.1.0') !== null)));
	console.log('got 1.0.1.0 1 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 1.0.1.0 2');
		return () => console.log('teardown 1.0.1.0 2 ' + (document.getElementById('m1.0.1.0') !== null));
	});
</script>

<i id="m1.0.1.0"></i>
<C12 />
