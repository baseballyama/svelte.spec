<script>
	import { getContext, hasContext, setContext } from 'svelte';
	import C16 from './C16.svelte';
	console.log('got 1.1 0 ' + String(getContext('a')));
	console.log('init 1.1 1');
	setContext('a', 1);
	console.log('had 1.1 3 ' + hasContext('c'));
	console.log('got 1.1 4 ' + String(getContext('a')));
</script>

<i id="m1.1"></i>
<C16 />
