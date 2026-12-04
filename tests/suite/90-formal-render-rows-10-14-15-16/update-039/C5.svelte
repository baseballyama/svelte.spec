<script>
	import { getContext, setContext } from 'svelte';
	console.log('got 0.0.0.2 0 ' + String(getContext('a')));
	setContext('c', 7);
	setContext('b', 6);
</script>

<i id="m0.0.0.2"></i>
