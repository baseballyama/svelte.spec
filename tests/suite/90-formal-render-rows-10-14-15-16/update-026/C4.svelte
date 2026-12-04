<script>
	import { getContext, setContext } from 'svelte';
	console.log('got 1.0.0 0 ' + String(getContext('a')));
	setContext('c', 8);
	console.log('got 1.0.0 2 ' + String(getContext('c')));
</script>

<i id="m1.0.0"></i>
