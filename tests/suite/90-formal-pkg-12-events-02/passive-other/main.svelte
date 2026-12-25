<script>
	import { called, dispatch, fn } from './calls.js';

	export const page = { dispatch, fn };

	let objects = $state.raw({
		e: { onwheel: fn('e', 'prevent') },
		f: { onclick: fn('f', 'prevent') }
	});
</script>

<svelte:window onwheel={function (...args) { called('window', this, args, 'prevent'); }} />
<svelte:body onwheelcapture={function (...args) { called('body', this, args, 'prevent'); }} ontouchend={function (...args) { called('body-touchend', this, args, 'prevent'); }} />
<div data-n="a" onwheel={function (...args) { called('a', this, args, 'prevent'); }}>a</div>
<div data-n="b" onwheelcapture={function (...args) { called('b', this, args, 'prevent'); }}>b</div>
<div data-n="c" onclick={function (...args) { called('c', this, args, 'prevent'); }}>c</div>
<div data-n="d" ontouchend={function (...args) { called('d', this, args, 'prevent'); }}>d</div>
<div data-n="e" {...objects.e}>e</div>
<div data-n="f" {...objects.f}>f</div>
<div data-n="g">g</div>
