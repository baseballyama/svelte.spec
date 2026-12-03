<script>
	import { getContext, setContext } from 'svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	$effect.pre(() => {
		console.log('init 1.0.0 0');
	});
	console.log('got 1.0.0 1 ' + String(getContext('c')));
	setContext('c', 1);
	$effect(() => {
		console.log('run 1.0.0 3');
		return () => console.log('teardown 1.0.0 3 ' + (document.getElementById('m1.0.0') !== null));
	});
</script>

<i id="m1.0.0"></i>
<C9 />
<C10 />
