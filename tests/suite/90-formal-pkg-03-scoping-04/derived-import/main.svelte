<script>
	import { derived, readable } from 'svelte/store';
	let a = $state('x');
	let b = $derived(a);
	const c = derived(readable('y'), (v) => v);
</script>

<p>{b}</p>
<p>{$c}</p>
