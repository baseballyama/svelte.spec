<script>
	import { getContext, hasContext, setContext } from 'svelte';
	console.log('had 0.1.1 0 ' + hasContext('c'));
	console.log('had 0.1.1 1 ' + hasContext('c'));
	setContext('c', 8);
	console.log('got 0.1.1 3 ' + String(getContext('a')));
	console.log('got 0.1.1 4 ' + String(getContext('a')));
</script>

<i id="m0.1.1"></i>
