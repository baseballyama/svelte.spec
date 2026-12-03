<script>
	import { getContext, hasContext, onDestroy, onMount, setContext } from 'svelte';
	console.log('got 2.0.0.0.0.0 0 ' + String(getContext('c')));
	setContext('b', 7);
	onDestroy(() => console.log('teardown 2.0.0.0.0.0 2 ' + (document.getElementById('m2.0.0.0.0.0') !== null)));
	console.log('init 2.0.0.0.0.0 3');
	console.log('had 2.0.0.0.0.0 4 ' + hasContext('b'));
	onMount(() => {
		console.log('run 2.0.0.0.0.0 5');
		return () => console.log('teardown 2.0.0.0.0.0 5 ' + (document.getElementById('m2.0.0.0.0.0') !== null));
	});
</script>

<i id="m2.0.0.0.0.0"></i>
