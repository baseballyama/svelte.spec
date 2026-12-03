<script>
	import { onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 0.0.1.0 0');
		return () => console.log('teardown 0.0.1.0 0 ' + (document.getElementById('m0.0.1.0') !== null));
	});
	console.log('init 0.0.1.0 1');
	$effect.pre(() => {
		console.log('init 0.0.1.0 2');
	});
	setContext('a', 7);
	setContext('a', 1);
</script>

<i id="m0.0.1.0"></i>
