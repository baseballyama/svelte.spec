<script>
	import { getContext, hasContext } from 'svelte';
	console.log('got 1.1.0 0 ' + String(getContext('c')));
	console.log('had 1.1.0 1 ' + hasContext('c'));
	console.log('init 1.1.0 2');
</script>

<i id="m1.1.0"></i>
