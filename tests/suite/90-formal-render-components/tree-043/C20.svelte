<script>
	import { getContext, onMount } from 'svelte';
	import C21 from './C21.svelte';
	import C22 from './C22.svelte';
	onMount(() => {
		console.log('run 2.0 0');
		return () => console.log('teardown 2.0 0 ' + (document.getElementById('m2.0') !== null));
	});
	$effect(() => {
		console.log('run 2.0 1');
		return () => console.log('teardown 2.0 1 ' + (document.getElementById('m2.0') !== null));
	});
	console.log('got 2.0 2 ' + String(getContext('b')));
</script>

<i id="m2.0"></i>
<C21 />
<C22 />
