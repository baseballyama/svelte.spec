<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	console.log('keys 1.2.1.1.1 0 ' + [...getAllContexts().keys()].join(','));
	setContext('b', 8);
	setContext('a', 3);
	console.log('got 1.2.1.1.1 3 ' + String(getContext('c')));
	$effect.pre(() => {
		console.log('init 1.2.1.1.1 4');
	});
</script>

<i id="m1.2.1.1.1"></i>
