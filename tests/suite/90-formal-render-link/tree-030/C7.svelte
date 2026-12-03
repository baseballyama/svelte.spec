<script>
	import { getAllContexts, setContext } from 'svelte';
	setContext('c', 8);
	setContext('c', 2);
	console.log('keys 1.0 2 ' + [...getAllContexts().keys()].join(','));
	console.log('init 1.0 3');
	$effect(() => {
		console.log('run 1.0 4');
		return () => console.log('teardown 1.0 4 ' + (document.getElementById('m1.0') !== null));
	});
</script>

<i id="m1.0"></i>
