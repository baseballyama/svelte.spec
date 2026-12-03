<script>
	import { getContext, onMount } from 'svelte';
	import C13 from './C13.svelte';
	console.log('got 2.0 0 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 2.0 1');
		return () => console.log('teardown 2.0 1 ' + (document.getElementById('m2.0') !== null));
	});
	onMount(() => {
		console.log('run 2.0 2');
		return () => console.log('teardown 2.0 2 ' + (document.getElementById('m2.0') !== null));
	});
</script>

<i id="m2.0"></i>
<C13 />
