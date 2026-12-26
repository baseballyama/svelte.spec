<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, log, number, read, text } from './page.svelte.js';
	import C2_0 from './C2_0.svelte';
	import C2_1 from './C2_1.svelte';

	export const instance = number();
	onDestroy(() => log.push('c0 teardown'));
	const d2 = {
		get current() {
			return [C2_0, C2_1][read(0)[0]];
		}
	};
</script>

<i id="1" {@attach element}>{text(read(1))}</i>
<d2.current p0={read(1)} p1={read(2)} p2={read(3)} bind:this={bound[2]} />
<i id="5" {@attach element}>{text(read(1))}</i>
