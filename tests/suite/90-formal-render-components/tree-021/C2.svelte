<script>
	import { getAllContexts, setContext } from 'svelte';
	console.log('keys 1 0 ' + [...getAllContexts().keys()].join(','));
	setContext('c', 5);
	$effect.pre(() => {
		console.log('init 1 2');
	});
</script>

<i id="m1"></i>
