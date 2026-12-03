<script>
	import { getContext } from 'svelte';
	import C5 from './C5.svelte';
	console.log('got 0.0.1 0 ' + String(getContext('a')));
	console.log('got 0.0.1 1 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 0.0.1 2');
		return () => console.log('teardown 0.0.1 2 ' + (document.getElementById('m0.0.1') !== null));
	});
</script>

<i id="m0.0.1"></i>
<C5 />
