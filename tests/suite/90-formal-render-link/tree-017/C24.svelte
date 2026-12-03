<script>
	import { getAllContexts, hasContext, onMount, setContext } from 'svelte';
	console.log('had 2.1 0 ' + hasContext('a'));
	onMount(() => {
		console.log('run 2.1 1');
		return () => console.log('teardown 2.1 1 ' + (document.getElementById('m2.1') !== null));
	});
	console.log('keys 2.1 2 ' + [...getAllContexts().keys()].join(','));
	setContext('b', 2);
</script>

<i id="m2.1"></i>
