<script>
	import { events, fn, log } from './page.js';

	export const page = events;

	let objects = $state.raw({
		a: {
			onclick: fn('a spread'),
			onwheel: null
		},
		c: {
			onclick: undefined,
			onmyevent: fn('c spread')
		}
	});
</script>

<div data-n="a" onclick={() => log('a onclick')} onwheel={() => log('a onwheel')} onmy-event={() => log('a onmy-event')} {...objects.a}>a</div>
<svelte:element this="div" data-n="b" onclick={() => log('b onclick')} onwheelcapture={() => log('b onwheelcapture')} onMyEvent={() => log('b onMyEvent')} onmyevent={() => log('b onmyevent')}>b</svelte:element>
<svelte:element this="div" data-n="c" onclick={() => log('c onclick')} on={() => log('c on')} {...objects.c}>c</svelte:element>
