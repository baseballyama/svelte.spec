<script>
	import { getContext, onMount, setContext } from 'svelte';
	setContext('a', 4);
	onMount(() => {
		console.log('run 2.2.0.0.0 1');
	});
	onMount(() => {
		console.log('run 2.2.0.0.0 2');
		return () => console.log('teardown 2.2.0.0.0 2 ' + (document.getElementById('m2.2.0.0.0') !== null));
	});
	console.log('got 2.2.0.0.0 3 ' + String(getContext('c')));
	$effect.pre(() => {
		console.log('init 2.2.0.0.0 4');
	});
</script>

<i id="m2.2.0.0.0"></i>
