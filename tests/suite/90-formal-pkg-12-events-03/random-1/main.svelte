<script>
	import { events, log } from './page.js';

	export const page = events;
</script>

<div data-n="a" onClick={() => log('a onClick')} onmyevent={() => log('a onmyevent')} onclickcapture={() => log('a onclickcapture')} onwheel={() => log('a onwheel')}>
	<div data-n="b" onclick={() => log('b onclick')} oninput={() => log('b oninput')} on={() => log('b on')} onmy-event={() => log('b onmy-event')}>
		<div data-n="c" onwheelcapture={() => log('c onwheelcapture')} onclick={() => log('c onclick')} oninputcapture={() => log('c oninputcapture')} ongotpointercapturecapture={() => log('c ongotpointercapturecapture')}>
			<div data-n="d" ongotpointercapture={() => log('d ongotpointercapture')} on={() => log('d on')} oninput={() => log('d oninput')} onclick={() => log('d onclick')}>
				<div data-n="e" on={() => log('e on')} onmyeventcapture={() => log('e onmyeventcapture')}>e</div>
			</div>
		</div>
	</div>
</div>
