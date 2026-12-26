<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';
	import { bound, element, log, number, read, text } from './page.svelte.js';
	import C2 from './C2.svelte';
	import C4_0 from './C4_0.svelte';
	import C4_1 from './C4_1.svelte';

	export const instance = number();
	onDestroy(() => log.push('c0 teardown'));
	const d4 = {
		get current() {
			return [C4_0, C4_1][read(1)[0]];
		}
	};
</script>

<i id="1" {@attach element}>{text(read(0))}</i>
<C2 p0={read(0)} bind:this={bound[2]} />
<d4.current p0={read(0)} bind:this={bound[4]} />
