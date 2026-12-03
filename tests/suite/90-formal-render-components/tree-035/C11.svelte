<script>
	import { hasContext, setContext } from 'svelte';
	setContext('b', 7);
	console.log('had 1.1 1 ' + hasContext('b'));
</script>

<i id="m1.1"></i>
