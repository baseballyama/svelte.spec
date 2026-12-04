<script>
	import { getContext, setContext } from 'svelte';
	setContext('b', 6);
	console.log('got 0.0.1.0.2 1 ' + String(getContext('b')));
	setContext('a', 6);
	console.log('init 0.0.1.0.2 3');
</script>

<i id="m0.0.1.0.2"></i>
