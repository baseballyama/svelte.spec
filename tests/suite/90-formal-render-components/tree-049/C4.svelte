<script>
	import { hasContext, onDestroy, onMount, setContext } from 'svelte';
	import C5 from './C5.svelte';
	setContext('a', 1);
	onMount(() => {
		console.log('run 1.0.0.0 1');
	});
	console.log('had 1.0.0.0 2 ' + hasContext('a'));
	onMount(() => {
		console.log('run 1.0.0.0 3');
		return () => console.log('teardown 1.0.0.0 3 ' + (document.getElementById('m1.0.0.0') !== null));
	});
	onDestroy(() => console.log('teardown 1.0.0.0 4 ' + (document.getElementById('m1.0.0.0') !== null)));
	$effect(() => {
		console.log('run 1.0.0.0 5');
		return () => console.log('teardown 1.0.0.0 5 ' + (document.getElementById('m1.0.0.0') !== null));
	});
</script>

<i id="m1.0.0.0"></i>
<C5 />
