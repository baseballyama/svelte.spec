<script>
	import { events, fn, log } from './page.js';

	export const page = events;

	let objects = $state.raw({
		a: {
			oNClickcapture: fn('a oNClickcapture'),
			onwheelcapture: fn('a onwheelcapture'),
			'onmy-event': fn('a onmy-event'),
			oncapture: fn('a oncapture'),
			onClick: fn('a onClick'),
			ongotpointercapturecapture: fn('a ongotpointercapturecapture')
		},
		b: {
			onwheelcapture: fn('b onwheelcapture'),
			'onmy-event': fn('b onmy-event'),
			onClick: fn('b onClick'),
			onclickcapture: fn('b onclickcapture')
		},
		d: {
			on: fn('d on'),
			'onmy-event': fn('d onmy-event'),
			ONgotpointercapture: fn('d ONgotpointercapture'),
			ONmyevent: fn('d ONmyevent'),
			oninput: fn('d oninput')
		},
		e: {
			ongotpointercapture: fn('e ongotpointercapture'),
			onClick: fn('e onClick'),
			'onmy-event': fn('e onmy-event'),
			onwheelcapture: fn('e onwheelcapture')
		}
	});
</script>

<div data-n="a" {...objects.a}>
	<div data-n="b" {...objects.b}>
		<div data-n="c" onmy-eventcapture={() => log('c onmy-eventcapture')} onmyevent={() => log('c onmyevent')}>c</div>
		<div data-n="d" {...objects.d}>d</div>
	</div>
	<div data-n="e" {...objects.e}>e</div>
</div>
