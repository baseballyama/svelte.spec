<script>
	import { getContext, setContext } from 'svelte';
	import C17 from './C17.svelte';
	import C18 from './C18.svelte';
	console.log('got 1.0.0.2 0 ' + String(getContext('a')));
	console.log('got 1.0.0.2 1 ' + String(getContext('c')));
	setContext('a', 2);
	setContext('c', 4);
	console.log('init 1.0.0.2 4');
	$effect(() => {
		console.log('run 1.0.0.2 5');
		return () => console.log('teardown 1.0.0.2 5 ' + (document.getElementById('m1.0.0.2') !== null));
	});
</script>

<i id="m1.0.0.2"></i>
<C17 />
<C18 />
