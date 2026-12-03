<script>
	import { getContext, setContext } from 'svelte';
	console.log('init 1.1.1.1.1 0');
	setContext('b', 2);
	console.log('got 1.1.1.1.1 2 ' + String(getContext('a')));
</script>

<i id="m1.1.1.1.1"></i>
