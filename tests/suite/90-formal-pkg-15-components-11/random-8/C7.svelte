<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { get } from './run.js';
	import { vars } from './state.svelte.js';
	setContext('b', 15);
	get(15, 'a');
</script>

{4};{vars[1]};
