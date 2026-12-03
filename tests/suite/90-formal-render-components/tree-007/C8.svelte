<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.1.1 0');
	});
	setContext('c', 5);
	setContext('a', 5);
	console.log('got 0.1.1 3 ' + String(getContext('b')));
	console.log('keys 0.1.1 4 ' + [...getAllContexts().keys()].join(','));
</script>

<i id="m0.1.1"></i>
