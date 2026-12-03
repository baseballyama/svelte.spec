<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	console.log('keys 1 0 ' + [...getAllContexts().keys()].join(','));
	console.log('got 1 1 ' + String(getContext('a')));
	setContext('a', 4);
	setContext('b', 3);
</script>

<i id="m1"></i>
