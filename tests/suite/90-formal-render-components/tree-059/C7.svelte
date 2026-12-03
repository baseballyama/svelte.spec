<script>
	import { getContext, onMount } from 'svelte';
	import C8 from './C8.svelte';
	console.log('got 0.0.1 0 ' + String(getContext('b')));
	console.log('init 0.0.1 1');
	console.log('init 0.0.1 2');
	console.log('init 0.0.1 3');
	onMount(() => {
		console.log('run 0.0.1 4');
		return () => console.log('teardown 0.0.1 4 ' + (document.getElementById('m0.0.1') !== null));
	});
</script>

<i id="m0.0.1"></i>
<C8 />
