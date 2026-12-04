<script>
	import { getContext, hasContext, setContext } from 'svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	$effect.pre(() => {
		console.log('init 0.0.1.1 0');
	});
	console.log('had 0.0.1.1 1 ' + hasContext('a'));
	console.log('got 0.0.1.1 2 ' + String(getContext('a')));
	setContext('c', 2);
	console.log('got 0.0.1.1 4 ' + String(getContext('b')));
	$effect(() => {
		console.log('run 0.0.1.1 5');
		return () => console.log('teardown 0.0.1.1 5 ' + (document.getElementById('m0.0.1.1') !== null));
	});
</script>

<i id="m0.0.1.1"></i>
<C7 />
<C8 />
