<script>
	import { events, fn, log } from './page.js';

	export const page = events;

	let objects = $state.raw({
		b: {
			onmyevent: fn('b onmyevent'),
			oncapture: fn('b oncapture'),
			'onmy-event': fn('b onmy-event'),
			Ongotpointercapture: fn('b Ongotpointercapture'),
			oNclick: fn('b oNclick'),
			onmyeventcapture: fn('b onmyeventcapture')
		},
		c: {
			ongotpointercapturecapture: fn('c ongotpointercapturecapture'),
			onClick: fn('c onClick'),
			on: fn('c on'),
			onclick: fn('c onclick'),
			ONwheel: fn('c ONwheel')
		}
	});
</script>

<div data-n="a" onClick={() => log('a onClick')} onmyeventcapture={() => log('a onmyeventcapture')} onmy-eventcapture={() => log('a onmy-eventcapture')} onclickcapture={() => log('a onclickcapture')}>
	<div data-n="b" {...objects.b}>
		<div data-n="c" {...objects.c}>
			<div data-n="d" onmy-event={() => log('d onmy-event')} onmyevent={() => log('d onmyevent')} ongotpointercapturecapture={() => log('d ongotpointercapturecapture')} onmyeventcapture={() => log('d onmyeventcapture')} oninput={() => log('d oninput')}>
				<div data-n="e" onmy-eventcapture={() => log('e onmy-eventcapture')} on={() => log('e on')} oncapture={() => log('e oncapture')} onclick={() => log('e onclick')} oninput={() => log('e oninput')}>e</div>
			</div>
		</div>
	</div>
</div>
