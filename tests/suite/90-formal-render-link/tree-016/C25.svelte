<script>
	import { getContext, hasContext, setContext } from 'svelte';
	console.log('had 2.1.0.0 0 ' + hasContext('a'));
	setContext('b', 1);
	console.log('got 2.1.0.0 2 ' + String(getContext('c')));
</script>

<i id="m2.1.0.0"></i>
