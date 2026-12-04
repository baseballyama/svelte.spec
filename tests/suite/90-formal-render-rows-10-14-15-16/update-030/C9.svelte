<script>
	import { getContext, setContext } from 'svelte';
	console.log('got 0.1.0.0 0 ' + String(getContext('a')));
	setContext('a', 6);
	console.log('init 0.1.0.0 2');
</script>

<i id="m0.1.0.0"></i>
