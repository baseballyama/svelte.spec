<script>
	import { getContext, setContext } from 'svelte';
	setContext('a', 6);
	setContext('a', 4);
	console.log('got 0.0.0 2 ' + String(getContext('b')));
	console.log('got 0.0.0 3 ' + String(getContext('b')));
	setContext('b', 5);
</script>

<i id="m0.0.0"></i>
