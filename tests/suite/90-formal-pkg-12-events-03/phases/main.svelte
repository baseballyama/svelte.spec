<script>
	import { events, log } from './page.js';

	export const page = events;
</script>

<div data-n="a" onclick={() => log('a onclick')} onclickcapture={() => log('a onclickcapture')} onwheel={() => log('a onwheel')} onwheelcapture={() => log('a onwheelcapture')} onmyevent={() => log('a onmyevent')} onmyeventcapture={() => log('a onmyeventcapture')} oncapturecapture={() => log('a oncapturecapture')}>
	<div data-n="b">
		<div data-n="c" onclick={() => log('c onclick')} onclickcapture={() => log('c onclickcapture')} onwheel={() => log('c onwheel')} onwheelcapture={() => log('c onwheelcapture')} onmyevent={() => log('c onmyevent')} onmyeventcapture={() => log('c onmyeventcapture')} oncapturecapture={() => log('c oncapturecapture')}>c</div>
	</div>
</div>
