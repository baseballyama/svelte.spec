<script>
	import { onMount, setContext } from 'svelte';
	import C3 from './C3.svelte';
	$effect(() => {
		console.log('run 0.0.0.0 0');
		return () => console.log('teardown 0.0.0.0 0 ' + (document.getElementById('m0.0.0.0') !== null));
	});
	setContext('a', 2);
	$effect(() => {
		console.log('run 0.0.0.0 2');
		return () => console.log('teardown 0.0.0.0 2 ' + (document.getElementById('m0.0.0.0') !== null));
	});
	onMount(() => {
		console.log('run 0.0.0.0 3');
		return () => console.log('teardown 0.0.0.0 3 ' + (document.getElementById('m0.0.0.0') !== null));
	});
	setContext('c', 7);
	$effect(() => {
		console.log('run 0.0.0.0 5');
		return () => console.log('teardown 0.0.0.0 5 ' + (document.getElementById('m0.0.0.0') !== null));
	});
</script>

<i id="m0.0.0.0"></i>
<C3 />
