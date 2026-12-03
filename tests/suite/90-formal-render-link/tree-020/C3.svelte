<script>
	import { getContext, onMount, setContext } from 'svelte';
	import C4 from './C4.svelte';
	$effect.pre(() => {
		console.log('init 0.0.1 0');
	});
	onMount(() => {
		console.log('run 0.0.1 1');
	});
	setContext('c', 9);
	setContext('b', 9);
	console.log('got 0.0.1 4 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 0.0.1 5');
		return () => console.log('teardown 0.0.1 5 ' + (document.getElementById('m0.0.1') !== null));
	});
</script>

<i id="m0.0.1"></i>
<C4 />
