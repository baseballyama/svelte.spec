<script>
	import { getContext, hasContext, setContext } from 'svelte';
	console.log('got 0.0.0.1.0 0 ' + String(getContext('b')));
	console.log('got 0.0.0.1.0 1 ' + String(getContext('c')));
	console.log('got 0.0.0.1.0 2 ' + String(getContext('b')));
	setContext('a', 9);
	console.log('had 0.0.0.1.0 4 ' + hasContext('c'));
</script>

<i id="m0.0.0.1.0"></i>
