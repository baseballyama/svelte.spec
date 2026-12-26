<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { element, log, number, text } from './page.svelte.js';

	let { p0, p1 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c1 teardown'));
</script>

<i id="8" {@attach element}>{text(p0)}</i>
