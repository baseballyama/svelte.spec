<script>
	import { hydratable } from 'svelte';
	import { render } from 'svelte/server';
	import Inner from './Inner.svelte';
	// a property of the result is read: a synchronous render, started by this asynchronous render
	const inner = render(Inner).body.includes('inner value');
	const outer = hydratable('k', () => 'outer value');
</script>

<p>{inner} {outer}</p>
