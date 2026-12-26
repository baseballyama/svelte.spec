<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { element, log, number, text } from './page.svelte.js';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c63 teardown'));
</script>

<i id="64" {@attach element}>{text(p2)}</i>
<i id="65" {@attach element}>{text(p2)}</i>
