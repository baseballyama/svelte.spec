<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	console.log('got 2.0.0.0 0 ' + String(getContext('c')));
	setContext('a', 7);
	console.log('init 2.0.0.0 2');
	onDestroy(() => console.log('teardown 2.0.0.0 3 ' + (document.getElementById('m2.0.0.0') !== null)));
</script>

<i id="m2.0.0.0"></i>
<C14 />
<C15 />
