<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { get } from './run.js';
	import { vars } from './state.svelte.js';
	setContext('a', 69);
	setContext('w83', 37);
	get(84, 'a');
</script>

t85;{vars[0]};
