<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { element, log, number, text } from './page.svelte.js';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c36 teardown'));
</script>

<i id="37" {@attach element}>{text(p2)}</i>
<i id="38" {@attach element}>{text(p2)}</i>
