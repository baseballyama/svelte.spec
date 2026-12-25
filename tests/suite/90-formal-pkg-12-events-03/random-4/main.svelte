<script>
	import { events, fn, log } from './page.js';

	export const page = events;

	let objects = $state.raw({
		c: {
			onclickcapture: fn('c onclickcapture'),
			ONinput: fn('c ONinput'),
			onmyeventcapture: fn('c onmyeventcapture'),
			oninput: fn('c oninput'),
			ongotpointercapture: fn('c ongotpointercapture'),
			onwheelcapture: fn('c onwheelcapture')
		},
		d: {
			onClick: fn('d onClick'),
			on: fn('d on'),
			onwheelcapture: fn('d onwheelcapture'),
			onmyeventcapture: fn('d onmyeventcapture'),
			onclick: fn('d onclick')
		},
		e: {
			ongotpointercapture: fn('e ongotpointercapture'),
			onmyevent: fn('e onmyevent'),
			'onmy-event': fn('e onmy-event'),
			onClick: fn('e onClick'),
			ongotpointercapturecapture: fn('e ongotpointercapturecapture'),
			oninput: fn('e oninput')
		}
	});
</script>

<div data-n="a" onclick={() => log('a onclick')} onmy-eventcapture={() => log('a onmy-eventcapture')} onwheel={() => log('a onwheel')} onmyevent={() => log('a onmyevent')} on={() => log('a on')}>
	<div data-n="b" onmy-eventcapture={() => log('b onmy-eventcapture')} onwheel={() => log('b onwheel')} ongotpointercapture={() => log('b ongotpointercapture')} onmyevent={() => log('b onmyevent')} oninputcapture={() => log('b oninputcapture')} oninput={() => log('b oninput')}>
		<div data-n="c" {...objects.c}>
			<div data-n="d" {...objects.d}>d</div>
			<div data-n="e" {...objects.e}>e</div>
		</div>
	</div>
</div>
