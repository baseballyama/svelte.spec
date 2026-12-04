<script>
	import { getContext, hasContext } from 'svelte';
	console.log('init 2.2.1.0 0');
	console.log('got 2.2.1.0 1 ' + String(getContext('a')));
	console.log('init 2.2.1.0 2');
	console.log('had 2.2.1.0 3 ' + hasContext('a'));
</script>

<i id="m2.2.1.0"></i>
