<script>
	import { getContext, hasContext, onMount, setContext } from 'svelte';
	setContext('c', 9);
	console.log('got 0.1.1.0.1.0 1 ' + String(getContext('b')));
	setContext('c', 1);
	console.log('had 0.1.1.0.1.0 3 ' + hasContext('b'));
	console.log('got 0.1.1.0.1.0 4 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 0.1.1.0.1.0 5');
		return () => console.log('teardown 0.1.1.0.1.0 5 ' + (document.getElementById('m0.1.1.0.1.0') !== null));
	});
</script>

<i id="m0.1.1.0.1.0"></i>
