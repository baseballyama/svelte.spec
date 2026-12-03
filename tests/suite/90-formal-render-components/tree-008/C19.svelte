<script>
	import { getAllContexts, getContext, hasContext, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 1.1 0');
		return () => console.log('teardown 1.1 0 ' + (document.getElementById('m1.1') !== null));
	});
	console.log('got 1.1 1 ' + String(getContext('a')));
	console.log('keys 1.1 2 ' + [...getAllContexts().keys()].join(','));
	setContext('a', 3);
	console.log('had 1.1 4 ' + hasContext('b'));
	$effect(() => {
		console.log('run 1.1 5');
		return () => console.log('teardown 1.1 5 ' + (document.getElementById('m1.1') !== null));
	});
</script>

<i id="m1.1"></i>
