<script>
	import { events, fn, log } from './page.js';

	export const page = events;

	let objects = $state.raw({
		e: {
			onClickcapture: fn('e onClickcapture'),
			'onmy-event': fn('e onmy-event'),
			on: fn('e on'),
			On: 'text',
			oNgotpointercapture: fn('e oNgotpointercapture')
		}
	});
</script>

<div data-n="a" on={() => log('a on')} onClickcapture={() => log('a onClickcapture')} onwheel={() => log('a onwheel')} onClick={() => log('a onClick')}>
	<div data-n="b" ongotpointercapturecapture={() => log('b ongotpointercapturecapture')} oninput={() => log('b oninput')} ongotpointercapture={() => log('b ongotpointercapture')} onwheelcapture={() => log('b onwheelcapture')} on={() => log('b on')}>
		<div data-n="c" onClickcapture={() => log('c onClickcapture')} onmy-eventcapture={() => log('c onmy-eventcapture')} onmyevent={() => log('c onmyevent')} on={() => log('c on')}>
			<div data-n="d" onclick={() => log('d onclick')} onClickcapture={() => log('d onClickcapture')} onwheelcapture={() => log('d onwheelcapture')} onmyevent={() => log('d onmyevent')} on={() => log('d on')}>d</div>
			<div data-n="e" {...objects.e}>e</div>
		</div>
	</div>
</div>
