<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, log, number, text } from './page.svelte.js';
	import C36_0 from './C36_0.svelte';
	import C36_1 from './C36_1.svelte';

	let { p0, p1, p2 } = $props();
	export const instance = number();
	onDestroy(() => log.push('c35 teardown'));
	const d36 = {
		get current() {
			return [C36_0, C36_1][p0[0]];
		}
	};
</script>

<d36.current p0={p0} p1={p1} p2={p2} bind:this={bound[36]} />
<i id="40" {@attach element}>{text(p2)}</i>
