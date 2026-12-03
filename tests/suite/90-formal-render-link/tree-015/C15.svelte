<script>
	import { getContext, onMount, setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.2.0.0.2 0');
	});
	onMount(() => {
		console.log('run 0.2.0.0.2 1');
		return () => console.log('teardown 0.2.0.0.2 1 ' + (document.getElementById('m0.2.0.0.2') !== null));
	});
	console.log('got 0.2.0.0.2 2 ' + String(getContext('c')));
	setContext('c', 6);
</script>

<i id="m0.2.0.0.2"></i>
