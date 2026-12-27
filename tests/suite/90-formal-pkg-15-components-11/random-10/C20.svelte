<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { get } from './run.js';
	import { vars } from './state.svelte.js';
	setContext('b', 24);
	get(63, 'a');
</script>

{vars[1]};
