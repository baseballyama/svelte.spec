<script>
	import { getContext, setContext } from 'svelte';
	setContext('c', 9);
	console.log('got 2.0.0.0.1.0 1 ' + String(getContext('a')));
	console.log('got 2.0.0.0.1.0 2 ' + String(getContext('a')));
</script>

<i id="m2.0.0.0.1.0"></i>
