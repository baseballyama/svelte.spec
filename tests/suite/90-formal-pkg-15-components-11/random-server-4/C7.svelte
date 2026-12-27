<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { get, say } from './run.js';
	let { p } = $props();
	setContext('b', 73);
	say(11, p);
	get(12, 'b');
	export function x() {
		return p;
	}
</script>

t13;t14;t15;
