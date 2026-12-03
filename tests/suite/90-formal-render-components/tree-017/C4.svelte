<script>
	import { getContext, onMount, setContext } from 'svelte';
	import C5 from './C5.svelte';
	$effect.pre(() => {
		console.log('init 1.0.0 0');
	});
	setContext('a', 8);
	onMount(() => {
		console.log('run 1.0.0 2');
		return () => console.log('teardown 1.0.0 2 ' + (document.getElementById('m1.0.0') !== null));
	});
	console.log('got 1.0.0 3 ' + String(getContext('a')));
	setContext('c', 2);
</script>

<i id="m1.0.0"></i>
<C5 />
