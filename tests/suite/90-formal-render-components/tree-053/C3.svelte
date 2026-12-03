<script>
	import { getContext, setContext } from 'svelte';
	console.log('got 0.0.0.0 0 ' + String(getContext('c')));
	setContext('c', 9);
	setContext('a', 3);
	setContext('b', 3);
</script>

<i id="m0.0.0.0"></i>
