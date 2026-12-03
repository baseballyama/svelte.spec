<script>
	import { hasContext, setContext } from 'svelte';
	console.log('init 1.1.0.1.0 0');
	console.log('had 1.1.0.1.0 1 ' + hasContext('c'));
	console.log('had 1.1.0.1.0 2 ' + hasContext('a'));
	setContext('a', 6);
	setContext('c', 1);
</script>

<i id="m1.1.0.1.0"></i>
