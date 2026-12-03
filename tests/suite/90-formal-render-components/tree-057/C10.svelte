<script>
	import { getContext, hasContext, setContext } from 'svelte';
	setContext('a', 3);
	console.log('had 0.1.1.1.0 1 ' + hasContext('b'));
	setContext('c', 1);
	console.log('got 0.1.1.1.0 3 ' + String(getContext('a')));
</script>

<i id="m0.1.1.1.0"></i>
