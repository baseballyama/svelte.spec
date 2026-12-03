<script>
	import { hasContext, setContext } from 'svelte';
	console.log('had 0.0.0.1.0 0 ' + hasContext('a'));
	setContext('a', 8);
	console.log('init 0.0.0.1.0 2');
</script>

<i id="m0.0.0.1.0"></i>
