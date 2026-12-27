<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { get } from './run.js';
	import { vars } from './state.svelte.js';
	setContext('b', 13);
	get(30, 'a');
</script>

t31;{vars[1]};t32;
