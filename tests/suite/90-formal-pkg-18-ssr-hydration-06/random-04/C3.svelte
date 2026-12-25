<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	setContext('h', 'c3');
	let s_a3 = $state('l');
	let s_b3 = $state('l');
	export { s_a3 as a3, s_b3 as b3 };
</script>

<i>{s_a3}</i>
